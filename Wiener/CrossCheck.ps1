# Run in a fresh PowerShell 7 session in the Wiener folder.
# Keep the enumeration. Replace synthetic division and the modular test.
$ErrorActionPreference='Stop'
$source=Get-Content -LiteralPath (Join-Path $PSScriptRoot Search.cs) -Raw
$source=$source.Replace('509,521,523,541','1009,1013,1019,1021')
$begin=$source.IndexOf('    // Return true precisely')
$end=$source.IndexOf('        if(removed>=2')
if($begin -lt 0 -or $end -le $begin){throw 'Unrecognized source layout'}
$alternate=@'
    // For nonzero roots the reciprocal P* has the same multiplicities.
    // Do not deflate P* before computing the gcd modulo a prime.
    int GcdDegree(int d, int which){
        int p=primes[which]; var inv=inverse[which];
        var f=buf1; var g=buf2;
        for(int i=0;i<=d;i++){
            f[i]=poly[d-i];
            if(i>0)g[i-1]=i*f[i]%p;
        }
        int a=d, b=d-1;
        while(b>0){
            while(a>=b){
                int q=f[a]*inv[g[b]]%p;
                for(int j=0;j<b;j++)
                    f[a-b+j]=(f[a-b+j]+(p-q)*g[j])%p;
                do { a--; } while(a>=0 && f[a]==0);
            }
            if(a<0)return b;
            int u=a; a=b; b=u;
            var h=f; f=g; g=h;
        }
        return 0;
    }
    void Test(int depth){
        visited++;
        var t=stack[depth];
        int d=t.diam-1;
        if(d<2)return;
        // Find the valuation at -1 by the Taylor coefficients of P(X-1).
        int removed=0;
        for(int j=0;j<=d;j++)poly[j]=t.pairs[j+1];
        for(int h=0;h<=d;h++){
            long sum=0, coeff=1;
            for(int i=h;i<=d;i++){
                sum+=coeff*poly[i];
                coeff=-(coeff*(i+1)/(i+1-h));
            }
            if(sum!=0)break;
            removed++;
        }
'@
$source=$source.Substring(0,$begin)+$alternate+[Environment]::NewLine+$source.Substring($end)
$source=$source.Replace('if(!Possible(d,i))return;', 'if(GcdDegree(d,i)<=Math.Max(0,removed-1))return;')
if(!$source.Contains('if(GcdDegree(d,i)')){throw 'Modular test not patched'}
Add-Type -TypeDefinition $source -CompilerOptions '/optimize+','/checked+'
$search=[WienerSearch]::new()
$expected=Get-Content -LiteralPath (Join-Path $PSScriptRoot Report.txt)
foreach ($n in 2..25) {
    $rows=$search.Run($n).TrimEnd() -split '\r?\n'
    $header=($expected | Where-Object { $_.StartsWith("n=$n ") })
    if (($header -replace ' sieve=.*','') -cne ($rows[0] -replace ' sieve=.*','')){throw "Header mismatch $n"}
    $hits=@($expected|Where-Object { $_.StartsWith("  survivor n=$n ") })
    if ($hits.Count -ne $rows.Length-1){throw "Candidate count mismatch $n"}
    for ($j=0;$j -lt $hits.Count;$j++){
        if ($hits[$j] -cne $rows[1+$j]){throw "Survivor mismatch $n"}
    }
    Write-Output $rows[0]
}
Write-Output 'PASS. Reciprocal sieve reproduces every final survivor and all tree counts.'
