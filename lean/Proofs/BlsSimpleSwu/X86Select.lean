import Proofs.BlsSimpleSwu.X86Trial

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
open Crypto.BlsFp6Mul (reduced product_reduced)
open Crypto.BlsSwuG (curveValue)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

variable {origin : Cpu} {second : Bool} {x y : Value}

theorem trial_root_reduced (h : trialRoot second origin = some y) : reduced y := by
  rw [trialRoot, BlsSwuG.referenceValue, root_value] at h
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact encoded_reduced z

def picked (u x y : Value) : Option Point := some (x,selectY u y)

structure Selected (base : Val) (origin current : Cpu) (x y : Value) : Prop extends
    LocalState base origin current 735 where
  xValue : value origin current (.work 5) = x
  yValue : value origin current (.work 6) = y
  valid : reduced y
  value : plan (parameter origin) = picked (parameter origin) x y

structure Rejected (base : Val) (origin current : Cpu) : Prop extends
    LocalState base origin current 1182 where
  value : plan (parameter origin) = none

def Selection (base : Val) (a b s t : Cpu) : Prop :=
  (∃ x y, Selected base a s x y ∧ Selected base b t x y) ∨ (Rejected base a s ∧ Rejected base b t)

theorem first_ready (h : FirstCopy base origin s) : TrialReady base origin s false := by
  refine ⟨⟨h.toLocalState,?_⟩,h.scale,h.first,?_⟩
  · rw [h.x]; exact candidate_reduced _
  · simp only [trialX, Bool.false_eq_true, ↓reduceIte, h.x]

theorem second_ready (h : Tried base origin s false) (miss : trialRoot false origin = none) :
    MulReady base origin s .secondX := by
  have cur := h.toLocalState
  rw [miss] at cur
  refine ⟨cur,?_,?_⟩
  · rw [Times.lhs,h.scale]; exact product_reduced _ _
  · rw [Times.rhs,h.first]; exact candidate_reduced _

theorem second_trial (c : TrialCall fast base) (h : Tried base c.cpu s false)
    (w : Wrote base c.cpu s t .secondX 5 (Times.secondX.result c.cpu s)) :
    TrialReady base c.cpu t true := by
  have value := w.result
  rw [Times.result, Times.lhs, Times.rhs, h.scale, h.first] at value
  refine ⟨⟨w.toLocalState,?_⟩,(Wrote.other c.gate.geometry w (.work 1) (by decide)).trans h.scale,
    (Wrote.other c.gate.geometry w (.work 3) (by decide)).trans h.first,?_⟩
  · rw [value]; exact product_reduced _ _
  · simp only [value,trialX,↓reduceIte]

theorem plan_trials (origin : Cpu) : plan (parameter origin) =
    chooseRoots (parameter origin) (scaled (parameter origin)) (candidateX origin)
      (trialRoot false origin) (trialRoot true origin) := by
  simp only [plan,choose,trialRoot,trialX,candidateX,Bool.false_eq_true,↓reduceIte]

theorem select_trial (h : Tried base origin s second) (success : trialRoot second origin = some y)
    (prior : second = true → trialRoot false origin = none) :
    Selected base origin s (trialX second origin) y := by
  have cur := h.toLocalState
  rw [success] at cur
  refine ⟨cur,h.x,h.y y success,trial_root_reduced success,?_⟩
  rw [plan_trials]
  cases second
  · rw [success]
    simp only [chooseRoots,picked,trialX,Bool.false_eq_true,↓reduceIte]
  · rw [prior rfl,success]
    simp only [chooseRoots,selectPoint, Option.map_some,picked,trialX,↓reduceIte]

theorem reject_trial (h : Tried base origin s true) (first : trialRoot false origin = none)
    (last : trialRoot true origin = none) : Rejected base origin s := by
  have cur := h.toLocalState
  rw [last] at cur
  refine ⟨cur,?_⟩
  rw [plan_trials, first,last]; rfl

theorem picked_pair (a b : TrialCall fast base) (same : SamePublic a.cpu b.cpu)
    (ha : Tried base a.cpu s second) (hb : Tried base b.cpu t second)
    (success : trialRoot second a.cpu = some y) (prior : second = true → trialRoot false a.cpu = none) :
    Selection base a.cpu b.cpu s t := by
  have right := select_trial hb ((trial_root_same same second).symm.trans success)
    (fun eq => (trial_root_same same false).symm.trans (prior eq))
  rw [← trial_same same] at right
  exact .inl ⟨_,y,select_trial ha success prior,right⟩

def selectionBound (fast : Bool) := candidateBound fast + (copyBlock false).length + trialBound fast + mulBound fast + trialBound fast

theorem paired_selection (a b : TrialCall fast base) (same : SamePublic a.cpu b.cpu) :
    ∃ ev sa sb, ev.length ≤ selectionBound fast ∧
      Path fast base a.authority a.cpu ev sa ∧ Path fast base b.authority b.cpu ev sb ∧
      Selection base a.cpu b.cpu sa sb := by
  obtain ⟨_,_,_,n,pa,pb,xa,xb⟩ := paired_candidate a.toMapping b.toMapping same
  obtain ⟨_,m,qa,qb,ya,yb⟩ := paired_first_copy a.toCopying b.toCopying same xa xb
  obtain ⟨_,_,_,r,ra,rb,za,zb⟩ := paired_trial a b same (first_ready ya) (first_ready yb)
  have prefixA := (pa.append qa).append ra
  have prefixB := (pb.append qb).append rb
  cases first : trialRoot false a.cpu with
  | some y =>
    refine ⟨_,_,_,?_,prefixA,prefixB,picked_pair a b same za zb first (by simp)⟩
    rw [List.length_append,List.length_append,m]
    exact (Nat.add_le_add (Nat.add_le_add_right n (copyBlock false).length) r).trans
      ((Nat.le_add_right _ (mulBound fast)).trans (Nat.le_add_right _ (trialBound fast)))
  | none =>
    have firstB := (trial_root_same same false).symm.trans first
    obtain ⟨_,_,_,k,ua,ub,wa,wb⟩ := paired_mul a.gate b.gate same (a.products .secondX) (b.products .secondX) (second_ready za first) (second_ready zb firstB)
    obtain ⟨_,_,_,j,va,vb,ta,tb⟩ := paired_trial a b same (second_trial a za wa) (second_trial b zb wb)
    refine ⟨_,_,_,?_,(prefixA.append ua).append va,(prefixB.append ub).append vb,?_⟩
    · simp only [List.length_append,m]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right n (copyBlock false).length) r) k) j
    · cases last : trialRoot true a.cpu with
      | some y => exact picked_pair a b same ta tb last (fun _ => first)
      | none => exact .inr ⟨reject_trial ta first last,
          reject_trial tb firstB ((trial_root_same same true).symm.trans last)⟩

#print axioms trial_root_reduced
#print axioms first_ready
#print axioms second_ready
#print axioms second_trial
#print axioms plan_trials
#print axioms select_trial
#print axioms reject_trial
#print axioms picked_pair
#print axioms paired_selection

end Crypto.BlsSimpleSwu.X86_64
