"""Replay the actual finite game certificates in checkpointed Lean kernel processes."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('label',choices=['10','10And11','12'])
parser.add_argument('--faster',action='store_true')
parser.add_argument('--prepare',action='store_true')
parser.add_argument('--until',type=int,help='last verification module, counting from zero')
parser.add_argument('--normalization',action='store_true',help='verify the eleven-question profile normalization')
parser.add_argument('--actual',action='store_true',help='join all certified roots to the trace lower bound')
parser.add_argument('--terminal',action='store_true',help='check the ordinary trace budget with the three additional savings')
args=parser.parse_args()
if args.terminal:
    args.actual=True
tag='Orbit'+args.label+'Packed'
scope='PEqualNP.Outside.OrdinaryPackedSearch.Isomorphism.'+tag
cache=here/('module-cache-'+tag+('-fast' if args.faster else ''))
cache.mkdir(exist_ok=True)
source=(here/(tag+'Certificate.lean')).read_text(encoding='utf8')
namespace='namespace '+scope+'\n'
core,body=source.split(namespace,1)
if args.faster:
    core=(here/'OrdinaryOrbitFaster.lean').read_text(encoding='utf8')
opening='open OrdinaryProfileChecker OrdinaryStockSearch CompactReplay\n'
body=body.removeprefix(opening)
proofs=body.index('set_option maxRecDepth 12000 in\nset_option maxHeartbeats')
data=body[:proofs]
body=body[proofs:]
close='\nend '+scope+'\n'
decls=[]
hashes={}

def write(name,text,deps=()):
    # The twelve-question and earlier certificates share the same search kernel.
    # Distinct data module names let a final proof import both certificates.
    if args.label=='12' and name!='OrbitCore':
        name=name.replace('Orbit','Orbit12',1)
        deps=[d if d=='OrbitCore' else d.replace('Orbit','Orbit12',1) for d in deps]
    imports=''.join('import '+d+'\n' for d in deps)
    signature='-- '+','.join(hashes[d] for d in deps)+'\n'
    output=(imports+signature+text).encode()
    path=cache/(name+'.lean')
    if not path.exists() or path.read_bytes()!=output:
        path.write_bytes(output)
    hashes[name]=hashlib.sha256(output).hexdigest()
    decls.append(name)

def chunk_arrays(text):
    arrays=re.compile(r'^private def (\w+) : Array Nat := #\[(.*)\]$',re.M)
    used=[]
    def split(m):
        name,inside=m.groups()
        items=re.findall(r'joinWords \[[^\]]*\]|0x[\da-f]+|\d+',inside)
        assert ','.join(items)==inside
        if len(items)<=64:
            return m.group(0)
        used.append(name)
        chunks=[]
        for i in range(0,len(items),64):
            chunks.append(f'private def {name}Chunk{i//64} : Array Nat := #['+','.join(items[i:i+64])+']')
        return '\n'.join(chunks+[f'private def {name} : Array (Array Nat) := #['+
                            ','.join(f'{name}Chunk{i}' for i in range(len(chunks)))+']'])
    text=arrays.sub(split,text)
    for name in used:
        text=re.sub(r'\b'+name+r'\[([^\]]+)\]\?\.getD (\d+)',r'(readTable '+name+r' (\1) \2)',text)
    return 'private def readTable (t : Array (Array Nat)) (i d : Nat) := ((t[i/64]?.getD #[])[i%64]?).getD d\n'+text

write('OrbitCore',core)
data=chunk_arrays(data)
for m in ['def fetch','def readHints','abbrev accept']:
    data=data.replace('private '+m,m)
data_deps=['OrbitCore']
if args.label=='12':
    # Elaborating all of the 12-query literals in one process exceeded 4 GiB.
    # Each piece contains independent closed arrays, which the kernel checks
    # before the combined lookup table imports them by their original names.
    limb=next(s for s in data.splitlines() if s.startswith('private def joinWords '))
    write('OrbitWords',namespace+opening+limb.removeprefix('private ')+close,['OrbitCore'])
    data=data.replace(limb+'\n','',1)
    chunks=re.compile(r'^private def (\w+Chunk\d+) : Array Nat := #\[.*\]\n',re.M)
    arrays=[m.group().removeprefix('private ') for m in chunks.finditer(data)]
    if not arrays:
        raise ValueError('12-query literal tables were not split into chunks')
    data=chunks.sub('',data)
    batch=[]
    length=0
    data_deps=['OrbitWords']
    for line in arrays+['']:
        if batch and (length+len(line)>90000 or not line):
            name=f'OrbitValues{len(data_deps)-1:03d}'
            write(name,namespace+opening+''.join(batch)+close,['OrbitWords'])
            data_deps.append(name)
            batch=[]
            length=0
        if line:
            batch.append(line)
            length+=len(line)
data_padding=len(decls)-1
write('OrbitData',namespace+opening+data+close,data_deps)
before,after=body.split('private theorem checked :',1)
groups=[]
bs=re.findall(r'set_option maxRecDepth 12000 in\nset_option maxHeartbeats \d+ in\nprivate theorem b\d+[^\n]+\n',before)
assert ''.join(bs)==before and bs
for at in range(0,len(bs),5):
    name=f'OrbitRows{at//5:03d}'
    write(name,namespace+opening+''.join(bs[at:at+5]).replace('private theorem','theorem')+close,['OrbitData'])
    groups.append(name)
write('OrbitComplete',namespace+opening+'private theorem checked :'+after,groups)
if args.normalization or args.actual:
    if args.label!='10And11':
        raise ValueError('normalization uses the 48 combined roots')
    numeric=decls.copy()
    structure=(here/'ThreeHoleElevenStructure.lean').read_text(encoding='utf8')
    extra='\n'.join(s for s in structure.splitlines() if s.startswith('import '))+'\n'
    write('TenAndSmall',extra+structure[structure.index('namespace PEqualNP.Outside.RectRigidSmall'):],['OrbitCore'])
    src=(here/'Ordinary11Orbit.part').read_text(encoding='utf8')
    normscope='PEqualNP.Outside.Ordinary11Orbit'
    pre='namespace '+normscope+'\n'
    post='\nend '+normscope+'\n'
    parts=re.split(r'(?=set_option maxHeartbeats 1200000 in\n(?:set_option maxRecDepth \d+ in\n)?private theorem candidate_table_block_)',src)
    assert len(parts)==38
    last=parts[-1].index('set_option maxHeartbeats 3000000 in\nset_option maxRecDepth 100000 in\ntheorem candidate_table_valid')
    tail=parts[-1][last:]
    parts[-1]=parts[-1][:last]
    write('NormalData',parts[0].replace('private def ','def ').replace('private theorem ','theorem ')+post,['TenAndSmall'])
    proof_groups=[]
    for j in range(1,len(parts),4):
        name=f'NormalRows{j:02d}'
        write(name,pre+''.join(parts[j:j+4]).replace('private theorem candidate_table_block_','theorem candidate_table_block_')+post,['NormalData'])
        proof_groups.append(name)
    write('NormalComplete',pre+tail+'\n#print axioms '+normscope+'.normalize_eleven_trace\n',proof_groups)
    if args.normalization and not args.actual:
        decls[:]=['OrbitCore']+decls[len(numeric):]
    else:
        mixed=(here.parent/'MixedTwoWeak.lean').read_text(encoding='utf8')
        p=mixed.index('namespace PEqualNP.Outside.RectangleSearch')
        k=mixed.index('namespace PEqualNP.Outside.Astra178.PortalAffine',p)
        write('ActualTrace',mixed[:p]+mixed[k:],['TenAndSmall'])
        bridge='''namespace PEqualNP.Outside.Ordinary10ProfileNormalization
open OrdinaryPackedSearch.Isomorphism.Orbit10And11Packed
private def within (i : Fin 9) : Fin 48 := ⟨i.val,by have hi := i.isLt; omega⟩
private theorem fuel_equal : ∀ i : Fin 9,startFuel (within i)=10 := by decide
private theorem stock_equal : ∀ (i : Fin 9) (q : Query),startStock (within i) q=logProfile i q.2 q.1 := by decide
theorem eleven_questions {qs : List Query} (s : RectangleSearch.Solves RectangleSearch.rect RectangleSearch.asks initialLeaves qs) : 11≤qs.length := by
  apply eleven_of_profiles _ s
  intro i qs solved supplies length
  apply no_solution (within i) solved
  · intro q
    rw [stock_equal]
    exact supplies q
  · rw [fuel_equal,length]
end PEqualNP.Outside.Ordinary10ProfileNormalization
'''
        glue=(here/'ElevenToTwelveGlue.part').read_text(encoding='utf8')
        at=glue.index('namespace PEqualNP.Outside.Astra178.Missing')
        write('Ordinary20',bridge+glue[:at],['NormalComplete','OrbitComplete'])
        write('Actual105',glue[at:],['Ordinary20','ActualTrace'])
        write('TwoWeak107',(here/'TwoWeak107.part').read_text(encoding='utf8'),['Actual105'])
        if args.terminal:
            astra=here.parent/'astra'
            compiler=(astra/'TerminalCompiler.lean').read_text(encoding='utf8')
            write('TerminalCompiler',compiler)
            ordinary=(astra/'TerminalOrdinary.part').read_text(encoding='utf8')
            write('TerminalOrdinary',ordinary,['Ordinary20','TerminalCompiler'])
if args.prepare:
    print(len(decls),'Lean modules prepared',flush=True)
    raise SystemExit(0)
if args.until is not None:
    decls=decls[:args.until+1+(data_padding if args.until>=1 else 0)]
script='''set -e
export LEAN_NUM_THREADS=1
export LEAN_PATH="/cache:$(/opt/lean/bin/lake env printenv LEAN_PATH)"
cd /cache
for unit in UNITS; do
  if [ ! -f "$unit.olean" ] || [ "$unit.lean" -nt "$unit.olean" ]; then
    echo "Checking $unit"
    /opt/lean/bin/lean -R /cache -j1 -DElab.async=false -o "$unit.next.olean" "$unit.lean"
    mv "$unit.next.olean" "$unit.olean"
  fi
done
'''.replace('UNITS',' '.join(decls))
cmd=['docker','run','--rm','--init','--pull=never','--network=none','--read-only',
     '--cap-drop=ALL','--security-opt=no-new-privileges','--user=1001:1001','--pids-limit=128',
     '--cpus=1','--memory=4g','--memory-swap=4g','--tmpfs=/tmp:rw,nosuid,nodev,mode=1777,size=90m',
     '--mount',f'type=bind,source={cache},target=/cache','--workdir','/repo/lean','--entrypoint=/bin/sh',
     'pnp-research-lean:37402f4','-c',script]
with (cache/'verify.log').open('ab') as log:
    raise SystemExit(subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT).returncode)
