\\ The numbers of the table of page one and the data of the figure: gp -q table.gp > table.out
default(realprecision,38);
int0(a,b)=intnum(u=a,b,exp(u^2/2));
m(y)=y*int0(0,y)-exp(y^2/2);
g=solve(y=1,2,m(y));
lam(a)=solve(y=1,6,m(y)-a);
om(D)=if(abs(D-1)<1e-20,g,my(r=sqrt(D-1));solve(y=r*(1+1e-9)+1e-9,g*sqrt(D)+0.01,int0(r,y)-exp(y^2/2)/y+r*exp((D-1)/2)/D));
bet(k)=solve(y=1,6,m(y)+(k-1)*m(y/(k-1)));
kn=[1/sqrt(2*Pi),sqrt(8/(9*Pi)),sqrt(Pi/8),45*Pi^(3/2)/(256*sqrt(2))];
f(x)=strprintf("%.8f",x);
print("gamma ",f(g),"  lambda(1) ",f(lam(1)));
foreach([[2,1],[3/2,2],[5/4,4],[11/10,10],[21/20,20]],c,w=om(c[2]);print("l_p, p = ",c[1],": price ",f(w),"  known ",f(sqrt(c[2])),"  ratio ",f(w/sqrt(c[2]))));
print("triangle: price ",f(4*g/3),"  known ",f(2*kn[2]),"  ratio ",f(2*g/3/kn[2]));
print("2 experts: ",f(g/2)," known ",f(kn[1])," ratio ",f(g/2/kn[1]));
print("3 experts: ",f(2*g/3)," known ",f(kn[2])," ratio ",f(2*g/3/kn[2]),"  gamma sqrt(pi/2) ",f(g*sqrt(Pi/2)));
print("4 experts: 0.99 to 1, known ",f(kn[3])," ratio ",f(0.99/kn[3])," to ",f(1/kn[3]));
print("5 experts: 1.065 to ",f(bet(5)/2)," known ",f(kn[4])," ratio ",f(1.065/kn[4])," to ",f(bet(5)/2/kn[4]));
print("# figure, left: p, price, known horizon, ratio");
for(i=1,40,p=1.05+(i-1)*0.95/39;D=1/(p-1);w=om(D);print(f(p)," ",f(w)," ",f(sqrt(D))," ",f(w/sqrt(D))));
print("# figure, right: k, lower bound gamma (k-1)/k, upper bound beta_k/2");
for(k=2,10,print(k," ",f(g*(k-1)/k)," ",f(bet(k)/2)));
quit
