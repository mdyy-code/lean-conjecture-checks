// Exhaustive search for small trees with a repeated Wiener root other than -1.
// Uses only C# and the .NET standard library. See the accompanying audit.
using System;
using System.Collections.Generic;
using System.Text;

public sealed class WienerSearch {
    const int MaxN=25, Width=MaxN+1;
    sealed class Rooted {
        public readonly int[] layer=new int[Width], pairs=new int[Width];
        public int height,diam;
        public string word;
        public Rooted(){layer[0]=1;}
        public Rooted(Rooted src,string name){
            Array.Copy(src.layer,layer,Width);
            Array.Copy(src.pairs,pairs,Width);
            height=src.height; diam=src.diam; word=name;
        }
        // Add branch b by a single edge joining the two roots. This object's
        // old storage is ignored, and the first root remains distinguished.
        public void Merge(Rooted a,Rooted b){
            height=Math.Max(a.height,b.height+1);
            diam=Math.Max(Math.Max(a.diam,b.diam),a.height+1+b.height);
            layer[0]=1;
            for(int i=1;i<=height;i++)
                layer[i]=(i<=a.height?a.layer[i]:0)+(i<=b.height+1?b.layer[i-1]:0);
            for(int i=1;i<=diam;i++)
                pairs[i]=(i<=a.diam?a.pairs[i]:0)+(i<=b.diam?b.pairs[i]:0);
            for(int i=0;i<=a.height;i++)
                for(int j=0;j<=b.height;j++)
                    pairs[i+1+j]+=a.layer[i]*b.layer[j];
        }
    }

    // Catalogue indexed by number of vertices, then by position in its list.
    readonly List<Rooted>[] trees=new List<Rooted>[Width];
    readonly Rooted[] stack=new Rooted[Width];
    readonly Rooted[] choices=new Rooted[Width];
    int target,cap;
    bool cataloguing;
    long visited;
    readonly int[] poly=new int[Width], buf1=new int[Width],buf2=new int[Width];
    readonly int[] primes={509,521,523,541};
    readonly int[][] inverse=new int[4][];
    StringBuilder found=new StringBuilder();
    readonly long[] passed=new long[4];
    long removedMinusOne;
    public WienerSearch(){
        for(int i=0;i<Width;i++){
            trees[i]=new List<Rooted>();
            stack[i]=new Rooted();
        }
        for(int i=0;i<primes.Length;i++){
            int m=primes[i];
            inverse[i]=new int[m]; inverse[i][1]=1;
            for(int j=2;j<m;j++)
                inverse[i][j]=m-(int)((long)(m/j)*inverse[i][m%j]%m);
            for(int j=1;j<m;j++)
                if(j*inverse[i][j]%m!=1) throw new Exception("nonprime modulus");
        }
        for(int n=1;n<=MaxN/2;n++){
            target=n; cap=n-1; cataloguing=true;
            Generate(n-1,0,1,0);
        }
    }
    string Code(int depth){
        var sb=new StringBuilder("(");
        for(int i=0;i<depth;i++) sb.Append(choices[i].word);
        return sb.Append(")").ToString();
    }
    // Enumerate child multisets in nondecreasing order of (size,index).
    void Generate(int left,int depth,int minSize,int minIndex){
        if(left==0){
            if(cataloguing)
                trees[target].Add(new Rooted(stack[depth],Code(depth)));
            else Test(depth);
            return;
        }
        int max=Math.Min(cap,left);
        for(int s=minSize;s<=max;s++){
            int rem=left-s;
            if(rem!=0 && rem<s)continue;
            var list=trees[s];
            for(int i=(s==minSize?minIndex:0);i<list.Count;i++){
                var b=list[i];
                choices[depth]=b;
                stack[depth+1].Merge(stack[depth],b);
                Generate(rem,depth+1,s,i);
            }
        }
    }
    // Return true precisely when gcd(P,P') mod p is nonconstant.
    // The inputs to each division have coefficients in [0,p).
    // Unreduced partial sums are at most 25*p^2, within Int32.
    bool Possible(int d,int which){
        int p=primes[which];
        int[] inv=inverse[which], f=buf1,g=buf2;
        for(int i=0;i<=d;i++){
            f[i]=(poly[i]%p+p)%p;
            if(i>0)g[i-1]=i*f[i]%p;
        }
        int a=d,b=d-1;
        while(b>0){
            int leading=inv[g[b]];
            for(int i=a;i>=b;i--){
                int t=(p-f[i]%p)*leading%p;
                for(int j=0;j<b;j++)f[i-b+j]+=t*g[j];
            }
            for(int j=0;j<b;j++)f[j]%=p;
            int rem=b-1;
            while(rem>=0 && f[rem]==0)rem--;
            if(rem<0)return true;
            a=b;b=rem;
            var tmp=g;g=f;f=tmp;
        }
        return false;
    }
    void Test(int depth){
        visited++;
        var t=stack[depth];
        int d=t.diam-1;
        if(d<2)return;
        int atMinusOne=0;
        for(int j=d;j>=0;j--){
            poly[j]=t.pairs[j+1];
            atMinusOne=poly[j]-atMinusOne;
        }
        int removed=0;
        while(atMinusOne==0 && d>=1){
            for(int i=1;i<d;i++)poly[i]-=poly[i-1];
            if(poly[d]!=poly[d-1])throw new Exception("inexact division");
            d--;removed++;
            for(int j=d;j>=0;j--)atMinusOne=poly[j]-atMinusOne;
        }
        if(removed>=2 && (target%2==1 || choices[depth-1].word.Length!=target || String.CompareOrdinal(Code(depth-1),choices[depth-1].word)<=0))removedMinusOne++;
        if(d<2)return;
        for(int i=0;i<primes.Length;i++){
            if(!Possible(d,i))return;
            passed[i]++;
        }
        found.Append("  survivor n=").Append(target).Append(" word=").Append(Code(depth))
             .Append(" minusOneMultiplicity=").Append(removed).Append(" counts=");
        for(int j=1;j<=t.diam;j++)found.Append(j==1?"":",").Append(t.pairs[j]);
        found.AppendLine();
    }
    public string Run(int n){
        if(n<2||n>MaxN)throw new ArgumentOutOfRangeException("n");
        visited=0;removedMinusOne=0;found.Clear();Array.Clear(passed,0,passed.Length);
        target=n;cap=n/2;cataloguing=false;
        Generate(n-1,0,1,0);
        long m=(n%2==0?trees[n/2].Count:0);
        long duplicates=m*(m-1)/2;
        return "n="+n+" centroidRooted="+visited+" duplicates="+duplicates+
               " freeTrees="+(visited-duplicates)+" minusOneRepeatFree="+removedMinusOne+
               " sieve="+String.Join(",",passed)+Environment.NewLine+found.ToString();
    }
    public static void Main(string[] args){
        int first=args.Length>0?int.Parse(args[0]):2;
        int last=args.Length>1?int.Parse(args[1]):25;
        var search=new WienerSearch();
        for(int n=first;n<=last;n++)Console.Write(search.Run(n));
    }
}
