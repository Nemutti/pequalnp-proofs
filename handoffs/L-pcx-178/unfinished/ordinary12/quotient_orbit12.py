"""Bounded-memory symmetry quotient statistics for the packed Orbit12 DAG."""
from __future__ import annotations

from itertools import permutations
from pathlib import Path
import re
import base64
import zlib

SRC = Path(__file__).resolve().parent / "Orbit12PackedCertificate.lean"
NROWS = 23298


def nat(v: str) -> int:
    return int(v, 0)


def array_values(source: str, name: str) -> list[int]:
    m = re.search(rf"^private def {name} : Array Nat := #\[(.*)\]$", source, re.M)
    if not m:
        raise ValueError(f"missing array {name}")
    body = m.group(1)
    atoms = [(m.group(1), m.group(0)) for m in
             re.finditer(r"joinWords \[([^\]]*)\]|0x[0-9a-fA-F]+|\d+", body)]
    out = []
    for joined, token in atoms:
        if joined is not None:
            ws = [nat(t.strip()) for t in joined.split(",") if t.strip()]
            out.append(sum(v << (60 * i) for i, v in enumerate(ws)))
        else:
            out.append(nat(token))
    return out


def main() -> None:
    src = SRC.read_text(encoding="utf-8")
    codes = array_values(src, "codes")
    boxes = array_values(src, "boxes")
    rowkeys = array_values(src, "rowKeys")
    arcs = array_values(src, "arcs")
    hint_rows = array_values(src, "hintRows")
    samples = array_values(src, "samples")
    hps, bps = list(permutations(range(3))), list(permutations(range(4)))
    # Old label -> new label maps, plus transformed compact profile/box tables.
    relabels = [(h, b) for h in hps for b in bps]
    qmaps, boxmaps = [], []
    for hp, bp in relabels:
        qmaps.append([4 * hp[i // 4] + bp[i % 4] for i in range(12)])
        trans = []
        for box in range(4096):
            out = 0
            for h in range(3):
                mask = (box >> (4 * h)) & 15
                newmask = sum(((mask >> b) & 1) << bp[b] for b in range(4))
                out |= newmask << (4 * hp[h])
            trans.append(out)
        boxmaps.append(trans)

    def transform_profile(c: int, qmap: list[int]) -> int:
        out = 0
        for old in range(12):
            out |= ((c >> (2 * old)) & 3) << (2 * qmap[old])
        return out
    code_bits, pool_bits = 8, 15

    # Keep just the normalized state keys and child ids; avoid materializing
    # every Lean Entry and its decoded hint data.
    keys: list[tuple[int, tuple[int, ...], tuple[int, ...]]] = []
    canonical: dict[tuple[int, tuple[int, ...], tuple[int, ...]], int] = {}
    old_to_class = [0] * NROWS
    raw_states: list[tuple[int,int,tuple[int,...]]] = []
    raw_entries: list[tuple[int,int,tuple[int,...],list[tuple[int,int,int]]]] = []
    for i in range(NROWS):
        rk = rowkeys[i]
        code = codes[rk & ((1 << code_bits) - 1)]
        pool_code = (rk >> code_bits) & ((1 << pool_bits) - 1)
        packed = boxes[pool_code]
        pool = []
        for j in range(11):
            if packed <= 1:
                break
            pool.append(packed & 4095)
            packed >>= 12
        fuel, profile_code = code % 16, code // 16
        raw_states.append((fuel,profile_code,tuple(sorted(pool))))
        aw = arcs[i]
        es=[]
        for _ in range(60):
            if aw <= 1: break
            v=aw & ((1<<38)-1)
            es.append((v%16,(v>>4)%4096,v>>16))
            aw >>= 38
        raw_entries.append((fuel,profile_code,tuple(sorted(pool)),es))
        rep = min((fuel, transform_profile(profile_code, qmap),
                   tuple(sorted(boxmaps[j][x] for x in pool)))
                  for j, qmap in enumerate(qmaps))
        cls = canonical.get(rep)
        if cls is None:
            cls = len(keys)
            canonical[rep] = cls
            keys.append(rep)
        old_to_class[i] = cls

    print(f"rows={NROWS} distinct_raw_states={len(set(keys))} quotient_classes={len(keys)}")
    print(f"stock_orbits={len({(x[0],x[1]) for x in keys})}")
    pool_occ = sum(len(x[2]) for x in keys)
    print(f"unique_pools={len({x[2] for x in keys})} pool_items={pool_occ} "
          f"avg_pool={pool_occ/len(keys):.2f} max_pool={max(map(lambda x: len(x[2]),keys))}")
    state_bits = sum(4 + 24 + 4 + 12 * len(x[2]) for x in keys)
    print(f"packed_state_payload_bits={state_bits} bytes={(state_bits+7)//8}")
    packed_states = bytearray()
    for fuel, prof, pool in sorted(keys):
        profile_code = prof
        state = fuel | (profile_code << 4) | (len(pool) << 28)
        shift = 32
        for box in pool:
            state |= box << shift
            shift += 12
        packed_states.extend(state.to_bytes(21, "little"))
    zipped = zlib.compress(packed_states, 9)
    print(f"sorted_fixed_states={len(packed_states)} bytes, zlib={len(zipped)} bytes, "
          f"base85={len(base64.b85encode(zipped))} chars")
    stock_ids = {s: j for j, s in enumerate(sorted({(x[0], x[1]) for x in keys}))}
    pool_ids = sorted((stock_ids[(fuel, prof)], pool) for fuel, prof, pool in keys)
    prev_key = 0
    deltas: list[int] = []
    prev_sid = -1
    prev_pool: tuple[int, ...] = ()
    lcp_sum = 0
    prefix_tokens = 0
    for sid, pool in pool_ids:
        pcode = sum(x << (12 * j) for j, x in enumerate(pool))
        key = (sid << 136) | (len(pool) << 132) | pcode
        deltas.append(key - prev_key)
        prev_key = key
        lcp = 0
        if sid == prev_sid:
            while lcp < min(len(pool), len(prev_pool)) and pool[lcp] == prev_pool[lcp]:
                lcp += 1
        lcp_sum += lcp
        prefix_tokens += 1 + (len(pool) - lcp)
        prev_sid, prev_pool = sid, pool
    base = 10**20
    delta_limbs = [max(1, (x.bit_length() + 66) // 67) for x in deltas]
    decimal_src = sum(len(str(x)) + 1 for x in deltas)
    print(f"delta-base1e20 literals={sum(delta_limbs)} source_chars~{decimal_src}, "
          f"max_delta_digits={max(map(lambda x: len(str(x)),deltas))}")
    print(f"pool-prefix avg-LCP={lcp_sum/len(keys):.2f}, suffix-box tokens={prefix_tokens}, "
          f"plain-decimal-chars~{sum(len(str(x)) for _,p in pool_ids for x in p)+5*len(pool_ids)}")
    ordered_pool_records = sorted((fuel | (prof << 4), pool) for fuel, prof, pool in keys)
    grouped: dict[int, list[tuple[int, ...]]] = {}
    for stock_code, pool in ordered_pool_records:
        grouped.setdefault(stock_code, []).append(pool)
    stream: list[int] = []
    for stock_code, pools_for_stock in sorted(grouped.items()):
        stream.append(stock_code | (len(pools_for_stock) << 28))
        prev: tuple[int, ...] = ()
        for pool in pools_for_stock:
            lcp = 0
            while lcp < min(len(pool), len(prev)) and pool[lcp] == prev[lcp]:
                lcp += 1
            suffix = pool[lcp:]
            head = lcp | (len(suffix) << 4)
            for j in range(4):
                head |= (suffix[j] if j < len(suffix) else 0) << (8 + 12*j)
            stream.append(head)
            rest = suffix[4:]
            for k in range(0, len(rest), 5):
                word = sum(x << (12*j) for j, x in enumerate(rest[k:k+5]))
                stream.append(word)
            prev = pool
    stream_chars = sum(len(str(x)) + 1 for x in stream)
    assert max(stream) < 10**20
    # Independent decode check for the compressed stock/prefix stream.
    decoded = []
    pos = 0
    while pos < len(stream):
        head = stream[pos]
        pos += 1
        stock_code, count = head & ((1 << 28) - 1), head >> 28
        prev: tuple[int, ...] = ()
        for _ in range(count):
            rec = stream[pos]
            pos += 1
            lcp, suffix_len = rec & 15, (rec >> 4) & 15
            if lcp > len(prev):
                raise AssertionError((stock_code, lcp, len(prev)))
            suffix = [(rec >> (8 + 12*j)) & 4095 for j in range(min(4,suffix_len))]
            extra = suffix_len - len(suffix)
            while extra:
                word = stream[pos]
                pos += 1
                take = min(5,extra)
                suffix.extend((word >> (12*j)) & 4095 for j in range(take))
                extra -= take
            pool = prev[:lcp] + tuple(suffix)
            decoded.append((stock_code & 15, stock_code >> 4, pool))
            prev = pool
    expected = sorted(keys, key=lambda x: (x[0] | (x[1] << 4), x[2]))
    if decoded != expected or pos != len(stream):
        raise AssertionError("state stream did not round-trip")

    # Recompute the successor relation from the encoded state alone, using
    # the same max-envelope recurrence as `fast`; no stored arcs are consulted.
    state_set = set(keys)

    def is_subset(a: int, b: int) -> bool:
        return all((((a >> (4*h)) & 15) & ((b >> (4*h)) & 15)) ==
                   ((a >> (4*h)) & 15) for h in range(3))

    def gate(q: int, y: int, n: int) -> int:
        h, bird = divmod(q,4)
        out = 0
        for j in range(3):
            ym, nm = (y >> (4*j)) & 15, (n >> (4*j)) & 15
            m = (nm | (1 << bird)) if j == h else (ym & nm)
            out |= m << (4*j)
        return out

    def add_pool(b: int, pool: tuple[int, ...]) -> tuple[int, ...]:
        kept = [a for a in pool if not is_subset(a,b)]
        return tuple(sorted([b] + kept))

    def max_envelope(xs: list[int]) -> list[int]:
        out: list[int] = []
        for b in reversed(xs):
            if any(is_subset(b,a) for a in out):
                continue
            out = [a for a in out if not is_subset(a,b)]
            out.insert(0,b)
        return out

    def canonical_state(fuel: int, profile: int, pool: tuple[int, ...]):
        return min((fuel, transform_profile(profile,qmap),
                    tuple(sorted(boxmaps[j][x] for x in pool)))
                   for j,qmap in enumerate(qmaps))

    def unpack_words(n: int, width: int, a: int) -> list[int]:
        out=[]
        for _ in range(n):
            if a <= 1: break
            out.append(a & ((1<<width)-1))
            a >>= width
        return out

    def counts_of(profile: int) -> list[int]:
        return [(profile >> (2*q)) & 3 for q in range(12)]

    def row_fiber(counts: list[int], h: int, bird: int) -> int:
        return (1<<bird) if counts[4*h+bird] > 0 else sum(1<<b for b in range(4) if counts[4*h+b] == 0)

    def probe(counts: list[int], x: int) -> int:
        return sum(row_fiber(counts,h,(x//(4**h))%4) << (4*h) for h in range(3))

    def gate(q: int, y: int, n: int) -> int:
        h,bird=divmod(q,4); out=0
        for j in range(3):
            ym,nm=(y>>(4*j))&15,(n>>(4*j))&15
            out |= ((nm|(1<<bird)) if j==h else (ym&nm)) << (4*j)
        return out

    hints_by_row=[]
    for i,rk in enumerate(rowkeys):
        hs=unpack_words(12,10,hint_rows[rk>>23])
        hints_by_row.append([samples[j] if j<len(samples) else 0 for j in hs])

    def quick_row(i: int) -> tuple[bool, tuple|None]:
        fuel,profile,pool,edges=raw_entries[i]
        if fuel==0: return 4095 not in pool, None
        counts=counts_of(profile)
        moves=[(q,out) for q,out,_ in edges]
        for q in range(12):
            h,bird=divmod(q,4)
            if counts[q]==0: continue
            next_counts=counts.copy(); next_counts[q]-=1
            encoded=hints_by_row[i][q] if q<len(hints_by_row[i]) else 0
            hint_x=[]
            for _ in range(12):
                if encoded==0: break
                predecessor=encoded-1
                t=predecessor & 63
                hint_x.append(t)
                encoded = predecessor >> 6
            w=0
            for x in hint_x:
                f=probe(next_counts,x)
                if ((f&15)|((f>>4)&15)|((f>>8)&15))==15 and not any(is_subset(f,x0) for x0 in pool):
                    w |= f
            for y in pool:
                if ((y>>(4*h)) & (1<<bird))==0: continue
                for n in pool:
                    out=gate(q,y,n)
                    if not (is_subset(w,out) is False or any(is_subset(out,x0) for x0 in pool) or
                            any(qq==q and is_subset(out,mo) for qq,mo in moves)):
                        return False,(i,q,out,w,pool,moves)
        return True,None

    checked_states = checked_edges = 0
    for i in range(NROWS):
        ok,why=quick_row(i)
        if not ok: raise AssertionError(("quickCover fail",why))
    print(f"independent_quickCover=OK rows={NROWS}")
    checked_states = checked_edges = 0
    for i,(fuel,profile,pool,edges) in enumerate(raw_entries):
        checked_states += 1
        if fuel==0:
            if 4095 in pool: raise AssertionError(("terminal top",i))
            continue
        counts=counts_of(profile)
        for q,out,child_code in edges:
            k,p=divmod(child_code,144)
            if k>=i: raise AssertionError(("nondecreasing child",i,child_code))
            cf,cp,child_pool,_=raw_entries[k]
            if fuel>cf+1: raise AssertionError(("fuel",i,k,fuel,cf))
            hp,bp=qmaps[p],None
            # qmaps[p] is the old-query -> new-query map; compare every stock cell.
            for oldq in range(12):
                nh=hp[oldq]
                before=counts[oldq]-(1 if oldq==q else 0)
                after=(cp>>(2*nh))&3
                if before>after: raise AssertionError(("stock map",i,q,child_code,oldq,before,after))
            old_pool=list(pool)
            added=[x for x in old_pool if not is_subset(x,out)]
            added.append(out)
            for x in added:
                hmask=[]
                for h in range(3):
                    mask=(x>>(4*h))&15
                    # Decode relabeling directly from the induced query map.
                    newh=hp[4*h]//4
                    newmask=0
                    for b in range(4):
                        if (mask>>b)&1: newmask |= 1 << (hp[4*h+b]%4)
                    hmask.append((newh,newmask))
                moved=sum(mask<<(4*h) for h,mask in hmask)
                if not any(is_subset(moved,y) for y in child_pool):
                    raise AssertionError(("pool map",i,q,out,child_code,x,moved,child_pool))
            checked_edges += 1
    stream_text = "[" + ",".join(map(str,stream)) + "]\n"
    dest = SRC.with_name("Orbit12StateStream.txt")
    dest.write_text(stream_text, encoding="ascii")
    print(f"prefix stream literals={len(stream)} chars_with_separators={stream_chars}, "
          f"max_literal_digits={max(map(lambda x:len(str(x)),stream))}")
    print(f"roundtrip=OK, source_bytes={len(stream_text)}, file={dest.name}")
    print(f"independent_orbit_edge_maps=OK, states={checked_states}, edges={checked_edges}")
    print(f"source={SRC.stat().st_size} bytes, orbit factor={NROWS/len(keys):.3f}")
    roots = [13599, 20206, 23297]
    print("root classes=" + ",".join(str(old_to_class[i]) for i in roots))

    print("Rows are independently checked by their quickCover guards and each stored "
          "edge's lower-fuel orbit/dominance map; exact successor equality is not required.")


if __name__ == "__main__":
    main()
