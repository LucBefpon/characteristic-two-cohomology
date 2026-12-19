"""Independent elimination order for the large weight spaces in E7 and E8.
The differential and Freudenthal predictions come from characters.py.
Process the transposed system d x = 0 in batches with a common last
variable. Choose one equation to solve that variable and substitute in
the others. Only the residual equations enter the binary echelon basis.
"""
from characters import Test

def elimination(self,monos):
    n=len(monos)
    if n<50:return Test.rk(self,monos)
    width=n.bit_length()
    mask=(1<<width)-1
    columns={}
    for j,m in enumerate(monos,1):
        for term in self.diff(m):
            key=bytes(term)
            columns[key]=(columns.get(key,0)<<width)|j
    # Leading variable of each equation in the low bits.
    batches=[[] for _ in range(n+1)]
    while columns:
        key,z=columns.popitem()
        batches[z&mask].append(z>>width)
    del columns
    values=[0]
    variables=0
    pivots={}
    def substitute(row):
        z=0
        while row:
            z^=values[row&mask]
            row>>=width
        return z
    for i in range(1,n+1):
        group=batches[i]
        if not group:
            values.append(1<<variables)
            variables+=1
            continue
        value=substitute(group.pop())
        values.append(value)
        for row in group:
            v=substitute(row)^value
            while v:
                k=v.bit_length()
                if k in pivots:v^=pivots[k]
                else:
                    pivots[k]=v
                    break
        group.clear()
    return n-variables+len(pivots)

class Large(Test):
    rk=elimination

if __name__=='__main__':
    for t,q in [('B3',4),('C3',5),('G2',5),('D4',4),('F4',4),('E6',4)]:
        g=Test(t)
        for deg in range(q+1):
            for w,ls in g.groups(deg).items():
                assert g.rk(ls)==elimination(g,ls),(t,deg,w)
        print('Both elimination methods agree:',t,q,flush=True)
    for t in ('E7','E8'):
        Large(t).verify(4)
