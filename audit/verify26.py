from pathlib import Path
import re,sys,os,subprocess as sp
root=Path(__file__).resolve().parents[1]
os.chdir(root)
logs=root/'audit/results'
logs.mkdir(exist_ok=True)
temp=root/'audit/generated'
temp.mkdir(exist_ok=True)
base=Path('audit/modules.txt').read_text().split()
extra=['Endpoints','FixedTail','ReverseAudit']
new=['Standard.'+s for s in 'Cubes TestPoint Cup Filtration Differential Lifting CupFilter Structure Serre Consequences Nonvacuity Pullback Shuffle CubicalRule PageCup Advance Coordinates TensorPage SecondOnly EdgeSecond WeakPull Final Ordinary CohRing Signed WeakGroups ClassicalInputs VertexQuotient VertexSerre Simplex SingularRing SerreLifting Transport VertexChains LocalTrivial VertexRing SerreBridge Theta ThetaBoundary ThetaCoords ThetaCup AWFaces AWRule AWProduct SimplexSquared SingularAlgebra Presentation Associativity Literature SingularChains SingularDuality ProductUniqueness FHT OneProduct Sources Collar Moving Change TotalFinite FreeCubes FreeBoundary Coefficient CoeffRel Monodromy Identification LocalProduct Shift DetectLoops SerreEight Assemble FromSerre LocalQuotient VectorRule VectorDescent CupQuotient LocalClasses SerreQuotient SerreEquivalence Paper'.split()]
mods=base+extra+new
assert len(set(mods))==238
ev=dict(os.environ,LEAN_PATH=os.pathsep.join([str(temp),str(root),str(root/'Audit22/build'),os.environ['LEAN_PATH']]))
def cmd(args,log):
 with log.open('w') as out:sp.run(['lean','-j2']+args,env=ev,stdout=out,stderr=sp.STDOUT,check=True)
 s=log.read_text()
 assert not re.search(r'warning:|error:|PANIC|uncaught|sorryAx',s),log
 return s
names=[]
for m in mods:
 path=Path('Audit22' if m in extra else '.')/(m.replace('.','/')+'.lean')
 src=path.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|sorryAx|implemented_by|native_decide)\b',src),m
 if m in base:
  names+=['R6.'+('C7' if m.startswith('C7') else m)+'.'+a for a in re.findall(r'^theorem (\w+)',src,re.M)]
 else:
  ns=[]
  for line in src.splitlines():
   if line.startswith('namespace '):ns.append(line.split()[1])
   if line.startswith('end ') and ns: ns.pop()
   if line.startswith('theorem '): names.append('.'.join(ns+[line.split()[1]]))
  if '--built' not in sys.argv:
   dest=temp/(m.replace('.','/')+'.olean')
   dest.parent.mkdir(exist_ok=True)
   cmd(['-o',str(dest),str(path)],logs/(m+'.log'))
assert len(set(names))==len(names)==1072
(logs/'Names.txt').write_text('\n'.join(names)+'\n')
q=temp/'Audit26.lean'
q.write_text(''.join('import '+m+'\n' for m in mods)+''.join('#print axioms '+n+'\n' for n in names)+
 ''.join('#print Standard.'+n+'\n' for n in ['collapsePaper','halperinPaper','FreeCubes.fixedVertices','FreeCubes.Cb','FreeCubes.boundary','SerreQuotient.source','SerreQuotient.PropositionSix','SerreQuotient.TheoremThree','Coeff.LocalH','Coeff.cob','Coeff.localMul','SerreEight.source','SerreEight.PropositionSix','SerreEight.TheoremThree','Coeff.Identification','Coeff.localCycles','Coeff.localExact','Coeff.localCup','Coeff.System','halperinFHT','collapseFHT','Singular.Chains','Singular.boundary','Singular.Homology','Singular.homEll','Singular.homEulerLaw','Singular.homPresentation','Based.serreProduct','Based.SingleProduct','halperinSources','collapseFromSources','Singular.Theta.Isomorphism','Singular.Theta.inducedMap','Singular.Theta.theta','Singular.Presentation','Based.Homology','Based.prop8','Based.TensorDescription','Based.tensorCup','Based.ConstantSystems','halperinLiterature','halperin1951','Serre1951','SerreLifting.ConditionR','SerreLifting.FinitePolyhedron','SerreLifting.Space','SerreLifting.HLP','Singular.Hatcher','Singular.CartanSerre','Singular.Comparison','Singular.EulerLaw','Singular.StructureLaw','Singular.finiteEll','Singular.aw','halperin26','Ordinary.Associative','WeakCohomology','PositiveQuotient','Vertex.Serre','Vertex.Second','Signed.component','Second.Comparison','Second.block','SerreE2','SerreE2Restriction','BasedComparison','finalHalperin','Conjecture','elliptic','ratPi','euler','CWApprox','WeakInvariant','Positive','Nonnegative','SerreTheorem','SerreWithEdge','Filtration.Collapse','halperin','restriction'])+
 ''.join('#check Standard.'+n+'\n' for n in ['finalCollapse','finalDifferentials','finalSurjective','leibniz','Filtration.pageRule','Filtration.backMul','Filtration.Rows.collapse','closedLift','Filtration.liftCriterion','Filtration.canonical','Filtration.pageSquared','cupFiltered','correct','allDifferentials','genuineInstance','directCollapse','nonzeroPage','rejectEmptyPage','rejectOld','higherSupport','fibreSurjective']))
from concurrent.futures import ThreadPoolExecutor
lines=q.read_text().splitlines(keepends=True)
def chunk(j):
 f=temp/('Chunk%d.lean'%j)
 f.write_text(''.join(lines[:len(mods)]+lines[len(mods)+j*len(names)//4:(len(mods)+(j+1)*len(names)//4 if j<3 else None)]))
 return cmd([str(f)],temp/('Chunk%d.log'%j))
with ThreadPoolExecutor(max_workers=4) as pool:
 s=''.join(pool.map(chunk,range(4)))
(logs/'Axioms.txt').write_text(s)
def check_axioms(s,names):
 for n in names:
  h=re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",s)
  assert h and not (h[1] and set(h[1].split(', '))-{'propext','Quot.sound','Classical.choice'}),n
check_axioms(s,names)
print('PASS',len(names),'theorems',flush=True)
tests=['SerreConvention.'+n for n in (
 'noZeroCube lastCoordinate ordinary filtered vertices ignoresFirst variesLast retained swapped detected'
).split()]
check_axioms(cmd(['audit/SerreConvention.lean'],logs/'SerreConvention.txt'),tests)
print('PASS',len(tests),'Serre convention checks',flush=True)
s=cmd(['--run','audit/ReplayFinal.lean']+mods,logs/'ReplayFinal.txt')
assert s.count('REPLAY ')==len(mods) and s.strip().endswith('PASS kernel replay and dependency checks')
print('PASS',len(mods),'modules',flush=True)
