using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;

// Search one fixed seven-gate DAG on the complete 4^3 placements. Query
// labels below 12 are individual cells, and a parity label costs one ticket.
class SevenMixedShapes {
    static ulong[] cells=new ulong[12], leaves=new ulong[4], truth=new ulong[1024];
    static int[] vectors=new int[64], left,right;
    static ulong[] may;
    static bool[] rootLabel=new bool[1048];
    static Dictionary<ulong,ulong> hull=new Dictionary<ulong,ulong>();
    static HashSet<string> seen=new HashSet<string>();
    static int limit;
    static bool halted;
    static ulong Hull(ulong g){
        ulong outp;
        if(hull.TryGetValue(g,out outp))return outp;
        int[] piv=new int[10];
        for(int p=0;p<64;p++)if((g&(1UL<<p))!=0){
            int v=vectors[p];
            for(int i=9;i>=0;i--)if((v&(1<<i))!=0){
                if(piv[i]==0){piv[i]=v;break;}v^=piv[i];
            }
        }
        outp=g;
        for(int p=0;p<64;p++)if((g&(1UL<<p))==0){
            int v=vectors[p];
            for(int i=9;i>=0;i--)if((v&(1<<i))!=0)v^=piv[i];
            if(v==0) outp|=1UL<<p;
        }
        if(hull.Count<130000)hull[g]=outp;
        return outp;
    }
    static string Key(int n,int fee,ulong[] need){
        char[] chars=new char[2+4*(n-3)];
        chars[0]=(char)n;chars[1]=(char)fee;
        for(int i=4;i<=n;i++)for(int k=0;k<4;k++)chars[2+4*(i-4)+k]=(char)(need[i]>>(16*k));
        return new string(chars);
    }
    // A point that loses every admissible leaf when a node is removed has
    // to visit that node, independently of all labels.  Seed those visits
    // and propagate implications shared by every still possible affine cut.
    static bool Tighten(ulong[] need) {
        int last=may.Length-1;
        for(int blocked=4;blocked<last;blocked++) {
            ulong[] avoid=new ulong[may.Length];
            Array.Copy(leaves,avoid,4);
            for(int i=4;i<=last;i++) if(i!=blocked)
                avoid[i]=avoid[left[i-4]]|avoid[right[i-4]];
            need[blocked]=~avoid[last];
        }
        bool changed=true;
        while(changed) {
            changed=false;
            for(int i=last;i>=4;i--) {
                int a=left[i-4], b=right[i-4];
                ulong r=Hull(need[i]);
                if((r&~may[i])!=0)return false;
                ulong mustA=r&~may[b], mustB=r&~may[a];
                ulong allA=ulong.MaxValue,allB=ulong.MaxValue;
                bool possible=false;
                foreach(ulong q in truth) {
                    if((mustA&~q)!=0 || (mustB&q)!=0)continue;
                    possible=true;
                    allA&=q;allB&=~q;
                    if((allA&~mustA)==0 && (allB&~mustB)==0)break;
                }
                if(!possible)return false;
                ulong accepted=may[i]&((may[a]&~allB)|(may[b]&~allA));
                if((r&~accepted)!=0)return false;
                if(r!=0 && accepted!=ulong.MaxValue) {
                    ulong bound=accepted;
                    for(int p=0;p<64;p++) {
                        ulong single=1UL<<p;
                        if((bound&single)!=0 && (r&single)==0 && (Hull(r|single)&~bound)!=0)
                            accepted&=~single;
                    }
                }
                ulong nA=need[a]|(r&allA),nB=need[b]|(r&allB);
                if(nA!=need[a]||nB!=need[b]||accepted!=may[i]||r!=need[i])changed=true;
                need[i]=r;need[a]=nA;need[b]=nB;may[i]=accepted;
            }
            for(int i=0;i<4;i++)if((need[i]&~may[i])!=0)return false;
        }
        return true;
    }
    static bool Solve(int n,int fee,ulong[] need){
        while(n>=4 && need[n]==0)n--;
        if(n<4)return true;
        if(halted)return false;
        ulong r=Hull(need[n]);
        if((r&~may[n])!=0)return false;
        if(!seen.Add(Key(n,fee,need)))return false;
        if(seen.Count>limit){halted=true;return false;}
        int a=left[n-4],b=right[n-4];
        ulong mustA=r&~may[b], mustB=r&~may[a];
        var sides=new HashSet<ulong>();
        for(int j=0;j<24+(fee==0?0:1024);j++){
            if(n==may.Length-1 && !rootLabel[j])continue;
            ulong v;
            if(j<24)v=(j&1)==0?cells[j/2]:~cells[j/2];
            else v=truth[j-24];
            ulong on=r&v,off=r&~v;
            if((mustA&v)!=mustA || (mustB&v)!=0 || !sides.Add(on))continue;
            ulong oldA=need[a],oldB=need[b];
            ulong newA=oldA|on,newB=oldB|off;
            if(a>=4){newA=Hull(newA);if((newA&~may[a])!=0)continue;}
            if(b>=4){newB=Hull(newB);if((newB&~may[b])!=0)continue;}
            need[a]=newA;need[b]=newB;
            bool ok=Solve(n-1,j<24?fee:fee-1,need);
            need[a]=oldA;need[b]=oldB;
            if(ok)return true;
            if(halted)return false;
        }
        return false;
    }
    static void Main(string[] args){
        for(int p=0;p<64;p++){
            int used=0,v=512;
            for(int h=0;h<3;h++){int b=(p>>(2*h))&3;used|=1<<b;cells[4*h+b]|=1UL<<p;if(b<3)v|=1<<(3*h+b);}
            for(int b=0;b<4;b++)if((used&(1<<b))==0)leaves[b]|=1UL<<p;
            vectors[p]=v;
        }
        for(int v=0;v<512;v++){
            for(int b=0;b<9;b++)if((v&(1<<b))!=0)truth[v]^=cells[4*(b/3)+b%3];
            truth[v+512]=~truth[v];
            int first=v&7,second=(v>>3)&7,third=v>>6;
            rootLabel[24+v]=rootLabel[24+v+512]=(first<=second && second<=third);
        }
        for(int j=0;j<8;j++)rootLabel[j]=true;
        limit=int.Parse(args[1]);
        int start=int.Parse(args[2]),count=int.Parse(args[3]);
        string[] rows=File.ReadAllLines(args[0]);
        for(int id=start;id<Math.Min(rows.Length,start+count);id++){
            int[][] edges=rows[id].Split(' ').Select(x=>x.Split('.').Select(int.Parse).ToArray()).ToArray();
            left=edges.Select(x=>x[0]).ToArray();right=edges.Select(x=>x[1]).ToArray();
            may=new ulong[edges.Length+4];Array.Copy(leaves,may,4);
            for(int i=4;i<may.Length;i++)may[i]=may[left[i-4]]|may[right[i-4]];
            ulong[] need=new ulong[may.Length];need[need.Length-1]=ulong.MaxValue;
            seen.Clear();halted=false;
            bool yes=(args.Length<6 || args[5]!="prune" || Tighten(need)) &&
                Solve(may.Length-1,args.Length>4?int.Parse(args[4]):4,need);
            Console.WriteLine("{0} {1} {2}",id,yes?"SAT":halted?"UNKNOWN":"UNSAT",seen.Count);
        }
    }
}
