import Proofs.BlsSimpleSwu.RISCVCurve
import Proofs.BlsSimpleSwu.RISCVRootBranch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul (product reduced product_reduced)
open Crypto.BlsSwuG (referenceValue)

variable {base : Addr} {s t u : CPU} {second : Bool}

def trialX (second : Bool) (origin : CPU) :=
  if second then product (scaled (parameter origin)) (candidateX origin) else candidateX origin

def trialRoot (second : Bool) (origin : CPU) := squareRoot (referenceValue (trialX second origin))

theorem trial_reduced (second : Bool) (origin : CPU) : reduced (trialX second origin) := by
  unfold trialX
  split
  · exact product_reduced _ _
  · exact candidate_reduced _

theorem trial_same {a b : CPU} (same : SamePublic a b) (second : Bool) :
    trialX second a = trialX second b := by
  simp only [trialX,candidateX,same.value]

theorem trial_root_same {a b : CPU} (same : SamePublic a b) (second : Bool) :
    trialRoot second a = trialRoot second b := by
  simp only [trialRoot,trial_same same]

structure TrialReady (base : Addr) (origin current : CPU) (second : Bool) : Prop extends
    CurveReady base origin current second where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  first : read (layout origin) current.mem (.work 3) = candidateX origin
  x : read (layout origin) current.mem (.work 5) = trialX second origin

structure Evaluated (base : Addr) (origin current : CPU) (second : Bool) : Prop extends
    RootReady base origin current second where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  first : read (layout origin) current.mem (.work 3) = candidateX origin
  x : read (layout origin) current.mem (.work 5) = trialX second origin
  value : read (layout origin) current.mem (.work 4) = referenceValue (trialX second origin)

theorem evaluate (c : Invocation base) (h : TrialReady base c.cpu s second)
    (w : Wrote base c.cpu s t (curveSite second) 4 (curveResult c.cpu s)) :
    Evaluated base c.cpu t second := by
  have val := w.value
  rw [curveResult,h.x] at val
  have next : (curveSite second).offset + 4 = (rootSite second).start := by cases second <;> rfl
  refine ⟨⟨next ▸ w.toLocalState,?_⟩,(w.other c (.work 1) (by decide)).trans h.scale,
    (w.other c (.work 3) (by decide)).trans h.first,(w.other c (.work 5) (by decide)).trans h.x,val⟩
  rw [val]
  exact encoded_reduced _

structure Tried (base : Addr) (origin current : CPU) (second : Bool) : Prop extends
    LocalState base origin current (nextRoot second (trialRoot second origin).isSome) where
  scale : read (layout origin) current.mem (.work 1) = scaled (parameter origin)
  first : read (layout origin) current.mem (.work 3) = candidateX origin
  x : read (layout origin) current.mem (.work 5) = trialX second origin
  y : ∀ y, trialRoot second origin = some y → read (layout origin) current.mem (.work 6) = y

theorem trial_branch (c : Invocation base) (p : Evaluated base c.cpu s second)
    (w : Rooted base c.cpu s t second) :
    ∃ out, Path c.cpu t [[Access.fetch (base + BitVec.ofNat 64 (statusOffset second)) 2]] out ∧
      Tried base c.cpu out second := by
  have eq : rootResult c.cpu s = trialRoot second c.cpu := by rw [rootResult,p.value,trialRoot]
  have status := w.status
  rw [eq] at status
  obtain ⟨path,post,mem⟩ := root_branch (second := second) c w.toLocalState _ status
  refine ⟨_,path,post,?_,?_,?_,?_⟩
  · rw [mem,w.other (.work 1) (by decide),p.scale]
  · rw [mem,w.other (.work 3) (by decide),p.first]
  · rw [mem,w.other (.work 5) (by decide),p.x]
  · intro y success
    rw [mem]; exact w.root y (eq.trans success)

def trialBound := (6 + BlsSwuG.RISCV64.instructionBound) + (6 + BlsFp2Sqrt.RISCV64.instructionBound) + 1

theorem paired_trial (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : TrialReady base a.cpu s second) (hb : TrialReady base b.cpu t second) :
    ∃ ev sa sb, ev.length ≤ trialBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Tried base a.cpu sa second ∧ Tried base b.cpu sb second := by
  obtain ⟨_,_,_,n,pa,pb,wa,wb⟩ := paired_curve a b same ha.toCurveReady hb.toCurveReady
  have la := evaluate a ha wa
  have lb := evaluate b hb wb
  obtain ⟨_,_,_,m,qa,qb,ra,rb⟩ := paired_root a b same la.toRootReady lb.toRootReady
    (la.value.trans ((congrArg referenceValue (trial_same same second)).trans lb.value.symm))
  obtain ⟨_,fa,sa⟩ := trial_branch a la ra
  obtain ⟨_,fb,sb⟩ := trial_branch b lb rb
  refine ⟨_,_,_,?_,(pa.append qa).append fa,(pb.append qb).append fb,sa,sb⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add_right (Nat.add_le_add n m) 1

#print axioms trial_reduced
#print axioms trial_same
#print axioms trial_root_same
#print axioms evaluate
#print axioms trial_branch
#print axioms paired_trial

end Crypto.BlsSimpleSwu.RISCV64
