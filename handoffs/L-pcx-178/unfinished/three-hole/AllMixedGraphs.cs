using System;
using System.IO;
using System.Collections.Generic;

// Enumerate every rooted graph built from four leaves and n binary nodes,
// identified up to leaf relabeling and canonical bottom-up operand order.
class AllMixedGraphs {
    static int n,count;
    static int[] lhs=new int[12],rhs=new int[12],pop=new int[1<<12];
    static int[,] longest=new int[12,4];
    static StreamWriter output;
    static void Add(int i,int key,int roots,int named) {
        if(i==4+n){
            if(pop[roots]!=1)return;
            for(int b=0;b<4;b++)if(longest[i-1,b]<3)return;
            count++;
            if(output!=null){
                for(int j=4;j<i;j++){if(j>4)output.Write(' ');output.Write(lhs[j]+"."+rhs[j]);}
                output.WriteLine();
            }
            return;
        }
        for(int b=1;b<i;b++)for(int a=0;a<b;a++){
            int order=32*b+a;
            if(order<key)continue;
            int seen=named;
            if(a<4){if(a>seen)continue;if(a==seen)seen++;}
            if(b<4){if(b>seen)continue;if(b==seen)seen++;}
            int future=(roots&~(1<<a)&~(1<<b))|(1<<i);
            if(pop[future]>4+n-i)continue;
            lhs[i]=a;rhs[i]=b;
            for(int x=0;x<4;x++)longest[i,x]=1+Math.Max(longest[a,x],longest[b,x]);
            Add(i+1,order,future,seen);
        }
    }
    static void Main(string[] args){
        n=int.Parse(args[0]);
        if(n<3||n>7)throw new ArgumentException();
        if(args.Length>1)output=new StreamWriter(args[1]);
        for(int x=1;x<pop.Length;x++)pop[x]=pop[x>>1]+(x&1);
        for(int i=0;i<4;i++)for(int b=0;b<4;b++)longest[i,b]=i==b?0:-99;
        Add(4,0,15,0);
        if(output!=null)output.Close();
        Console.WriteLine("count {0}: {1}",n,count);
    }
}
