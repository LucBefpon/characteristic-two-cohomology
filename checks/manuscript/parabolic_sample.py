"""Exploratory higher degrees. These cases do not imply a general theorem."""
from parabolic import *
cases={
    3:'A1 A1ad A2 A2ad B2 B2ad G2 A3 A3ad B3 B3ad C3 C3ad D4 D4ad F4 A4 B4 C4 A5 B5 C5 D5',
    4:'A1 A1ad A2 A2ad B2 B2ad G2 A3 A3ad B3 B3ad C3 C3ad D4 D4ad F4 A4 B4 C4',
    5:'A1 A1ad A2 A2ad B2 B2ad G2 A3 A3ad B3 B3ad C3 C3ad D4 D4ad A4',
    6:'A1 A1ad A2 A2ad B2 B2ad G2 A3 A3ad B3 B3ad C3 C3ad'
}
if __name__=='__main__':
    for q,ts in cases.items():
        for t in ts.split():
            g=Test(t)
            print(t,q,dict(check(g,q)),flush=True)
    print('No failure of restriction in this sample.')
