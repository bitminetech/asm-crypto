import Proofs.BlsSimpleSwu.X86Curve
import Proofs.BlsSimpleSwu.X86Root

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp6Mul (product reduced product_reduced)
open Crypto.BlsSwuG (referenceValue)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

variable {second : Bool}

def nextRoot (second success : Bool) : Nat :=
  if success then 735 else if second then 1182 else 658

structure TrialCall (fast : Bool) (base : Val) extends Evaluating fast base where
  roots : ∀ b : Bool, @BlsG2Uncompress.X86_64.RootRoom ⟨fast⟩ ((rootSite b).target fast base)
    authority (slots fast base (rootSite b) cpu)
  statusTarget : ∀ b, X86.canonical (base + statusDestination b) = true

def trialX (second : Bool) (origin : Cpu) :=
  if second then product (scaled (parameter origin)) (candidateX origin) else candidateX origin

def trialRoot (second : Bool) (origin : Cpu) := squareRoot (referenceValue (trialX second origin))

theorem trial_reduced (second : Bool) (origin : Cpu) : reduced (trialX second origin) := by
  unfold trialX
  split
  · exact product_reduced _ _
  · exact candidate_reduced _

theorem trial_same {a b : Cpu} (same : SamePublic a b) (second : Bool) :
    trialX second a = trialX second b := by
  simp only [trialX,candidateX,same.value]

theorem trial_root_same {a b : Cpu} (same : SamePublic a b) (second : Bool) :
    trialRoot second a = trialRoot second b := by
  simp only [trialRoot,trial_same same]

structure TrialReady (base : Val) (origin current : Cpu) (second : Bool) : Prop extends
    CurveReady base origin current second where
  scale : value origin current (.work 1) = scaled (parameter origin)
  first : value origin current (.work 3) = candidateX origin
  x : value origin current (.work 5) = trialX second origin

structure Evaluated (base : Val) (origin current : Cpu) (second : Bool) : Prop extends
    RootReady base origin current second where
  scale : value origin current (.work 1) = scaled (parameter origin)
  first : value origin current (.work 3) = candidateX origin
  x : value origin current (.work 5) = trialX second origin
  value : value origin current (.work 4) = referenceValue (trialX second origin)

theorem evaluate (c : TrialCall fast base) (h : TrialReady base c.cpu s second)
    (w : Wrote base c.cpu s t (curveSite second) 4 (curveResult c.cpu s)) :
    Evaluated base c.cpu t second := by
  have val := w.result
  rw [curveResult,h.x] at val
  have next : (curveSite second).offset + 5 = (rootSite second).start := by cases second <;> rfl
  refine ⟨⟨next ▸ w.toLocalState,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,
    (Wrote.other c.gate.geometry w (.work 3) (by decide)).trans h.first,(Wrote.other c.gate.geometry w (.work 5) (by decide)).trans h.x,val⟩
  rw [val]
  exact encoded_reduced _

structure Tried (base : Val) (origin current : Cpu) (second : Bool) : Prop extends
    LocalState base origin current (nextRoot second (trialRoot second origin).isSome) where
  scale : value origin current (.work 1) = scaled (parameter origin)
  first : value origin current (.work 3) = candidateX origin
  x : value origin current (.work 5) = trialX second origin
  y : ∀ y, trialRoot second origin = some y → value origin current (.work 6) = y


theorem trial_branch (p : Evaluated base a s second) (w : Rooted base a s t second)
    (branch : Routed second t u) : Tried base a u second := by
  have eq : rootResult a s = trialRoot second a := by rw [rootResult,p.value,trialRoot]
  have pc : u.rip = base + BitVec.ofNat 64 (nextRoot second (trialRoot second a).isSome) := by
    rw [branch.pc,w.cursor.pc,w.status,eq,BitVec.add_assoc]
    cases (trialRoot second a).isSome <;> cases second <;> rfl
  have keep (op : Operand) : value a u op = value a t op := by unfold value; rw [branch.memory]
  refine ⟨w.toLocalState.unchanged_step pc branch.live (by rw [branch.registers])
    (by rw [branch.registers]) (by rw [branch.registers]) (by rw [branch.registers]) branch.memory,?_,?_,?_,?_⟩
  · rw [keep,w.other (.work 1) (by decide),p.scale]
  · rw [keep,w.other (.work 3) (by decide),p.first]
  · rw [keep,w.other (.work 5) (by decide),p.x]
  · intro y success
    rw [keep]; exact w.root y (eq.trans success)

def trialBound (fast : Bool) := (4 + @BlsSwuG.X86_64.instructionBound ⟨fast⟩) +
  (4 + BlsFp2Sqrt.X86_64.instructionBound) + 2

theorem paired_trial (a b : TrialCall fast base) (same : SamePublic a.cpu b.cpu)
    (ha : TrialReady base a.cpu s second) (hb : TrialReady base b.cpu t second) :
    ∃ ev sa sb, ev.length ≤ trialBound fast ∧
      Path fast base a.authority s ev sa ∧ Path fast base b.authority t ev sb ∧
      Tried base a.cpu sa second ∧ Tried base b.cpu sb second := by
  letI : BlsSwuG.X86_64.FeatureProfile := ⟨fast⟩
  letI : BlsFp2Sqrt.X86_64.SqrtBuild := ⟨fast⟩
  obtain ⟨_,_,_,n,pa,pb,wa,wb⟩ := paired_curve a.toEvaluating b.toEvaluating same ha.toCurveReady hb.toCurveReady
  have la := evaluate a ha wa
  have lb := evaluate b hb wb
  obtain ⟨_,x,y,m,qa,qb,ra,rb⟩ := paired_root a.gate b.gate same (a.roots second) (b.roots second)
    la.toRootReady lb.toRootReady (la.value.trans ((congrArg referenceValue (trial_same same second)).trans lb.value.symm))
  have pos : (rootSite second).offset + 5 = statusOffset second := by cases second <;> rfl
  obtain ⟨e,fa,fb,sa,sb,len⟩ := status_paired fast second x y
    (by rw [← pos]; exact ra.cursor.pc) (by rw [← pos]; exact rb.cursor.pc)
    ra.cursor.live rb.cursor.live (ra.toLocalState.loaded a.gate) (rb.toLocalState.loaded b.gate)
    a.gate.code b.gate.code (a.statusTarget second)
  refine ⟨_,_,_,?_,(pa.append qa).append (.wrapper fa),(pb.append qb).append (.wrapper fb),
    trial_branch la ra sa,trial_branch lb rb sb⟩
  rw [List.length_append,List.length_append,len]
  exact Nat.add_le_add_right (Nat.add_le_add n m) 2

#print axioms trial_reduced
#print axioms trial_same
#print axioms trial_root_same
#print axioms evaluate
#print axioms trial_branch
#print axioms paired_trial

end Crypto.BlsSimpleSwu.X86_64
