import numpy
numpy.set_printoptions(threshold=100000)
# def thMo(n):
#     c=0
#     while (n):
#         c+=n&1
#         n>>=1
#     return c & 1

# [print(thMo(i)) for i in range(10)]

class vertex:
    def __init__(self):
        self.adjacent = set();
        self.edges = set();

initialV = [vertex() for i in range(10)]
for i in range(9):
    initialV[i].adjacent.add(initialV[i+1])
# print("hi")

def adjToIncT(adj):
    a=[]
    for i in range(len(adj)):
        for j in range(i+1,len(adj)):
            if adj[i][j]==1:
                adding = [0 for i in range(len(adj))]
                adding[i]=1
                adding[j]=1
                a+=[adding]
    return numpy.array(a)


def adjLine(adj):
    incidenceT = adjToIncT(adj)
    adjL = numpy.matmul(incidenceT,numpy.transpose(incidenceT))
    for i in range(len(adjL)):
        adjL[i][i]-=2
    return adjL

def createLine(n):
    m=[[0 for i in range(n)] for i in range(n)]
    for i in range(1,n-1):
        m[i][i-1]=1
        m[i][i+1]=1
    m[0][1]=1
    m[n-1][n-2]=1

    return m

def addpt(m,edges):
    newPt = [(1 if (i in edges) else 0) for i in range(len(m)+1)]
    newM = [m[i]+([1] if i in edges else [0]) for i in range(len(m))] + [newPt]
    return newM
# n = 12
# m = [[0 for i in range(n+1)] for i in range(n)]
# for i in range(1,n-1):
#     m[i][i-1]=1
#     m[i][i+1]=1
# m[0][1]=1
# m[n-1][n-2]=1
# m[5][n]=1
# # m[n//2][n+1]=1
# extraV=[0 for _ in range(n+1)]
# extraV[5]=1
# m+=[extraV]
# m+=[extraV]

def numberToBase(n, b):
    if n == 0:
        return [0]
    digits = []
    while n:
        digits.append(int(n % b))
        n //= b
    return digits[::-1]

m=createLine(20)
m=addpt(m,[9])
m=addpt(m,[9])
# m=addpt(m,[9])
m=addpt(m,[9])
m=addpt(m,[9])
# m=addpt(m,[10])
# m=addpt(m,[10])
a1 = numpy.array(m)
last = numpy.sum(a1)/2
print(numpy.sum(a1)/2)
for i in range(3):
    # print(numpy.sum(a1)/2)
    a1=adjLine(a1)
    print(numpy.sum(a1)/2)
    last = numpy.sum(a1)/2
# print(a1)
# print(adjLine(adjLine(adjLine(adjLine(a1)))))

