import Proofs.BlsHashToG2Point.ARMRetain
import Proofs.BlsHashToG2Point.ARMClearInstall
import Proofs.BlsHashToG2Point.ARMClearRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.HMACSHA256 (stackRegion)

def installed (l : Layout) (base : BitVec 64) (s : Arm64.State) (i : Phase) : Prop :=
  if i = .clear then Clear.Placement l base s else placed l base s i

structure Request (l : Layout) (base : BitVec 64) (i : Phase) (s : Arm64.State) : Prop where
  resources : Entry l base s
  install : installed l base s i
  operands : i.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)
  data : i.Data l s.mem

inductive Service (l : Layout) (base : BitVec 64) (i : Phase) (s : Arm64.State) (e : List InstructionObservation) (t : Arm64.State) : Prop where
  | early (r : Route l base s e t)
  | clear (eq : i = .clear) (h : ClearCall.Setup l base s)
      (run : ClearCall.Run h e t)

structure Served (l : Layout) (base : BitVec 64) (i : Phase) (s : Arm64.State) (e : List InstructionObservation) (t : Arm64.State) : Prop where
  path : Service l base i s e t
  effect : i.Effect l s.mem t.mem (t.readReg64 .x0)

def callBound (i : Phase) : Nat := stageBound i + BlsClearCofactor.ARM64.stepsBound

variable {l : Layout} {base : BitVec 64} {s t : Arm64.State} {i : Phase} {e : List InstructionObservation}

theorem Request.early (a : Request l base i s) (other : i ≠ .clear) :
    Started l base i s := by
  have p := a.install
  rw [installed,if_neg other] at p
  exact ⟨a.resources,p,a.operands,a.data⟩

theorem Request.clear (a : Request l base .clear s) : ClearCall.Setup l base s := by
  have p := a.install
  rw [installed,if_pos rfl] at p
  exact Clear.clear a.resources p a.operands a.data.input

theorem Request.pair (a : Request l base i s) (b : Request l base i t)
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr)
    : ∃ u v e, e.length ≤ callBound i ∧ Served l base i s e u ∧ Served l base i t e v := by
  by_cases last : i = .clear
  · subst i
    obtain ⟨u,v,log,bound,p,q⟩ := ClearCall.pair a.clear b.clear sp link
    exact ⟨u,v,log,Nat.le_trans bound (Nat.le_add_left _ _),
      ⟨.clear rfl a.clear p,p.result⟩,⟨.clear rfl b.clear q,q.result⟩⟩
  obtain ⟨u,v,log,bound,p,q⟩ := Started.pair (a.early last) (b.early last) sp link
  exact ⟨u,v,log,Nat.le_trans bound (Nat.le_add_right _ _),
    ⟨.early p.route,p.effect⟩,⟨.early q.route,q.effect⟩⟩

theorem Service.resumed (path : Service l base i s e t) : Resumed s t := by
  cases path with
  | early r => exact r.resumed
  | clear _ _ r =>
    exact Resumed.of_abi r.pc r.live r.abi

theorem Service.frame (room : Room l (s.sp) 2912) (path : Service l base i s e t)
    (p : BitVec 64) (work : ¬l.work.Contains p) (stack : ¬(stackRegion (s.sp) 2912).Contains p)
    (point : i = .clear → ¬(BlsG2Double.pointRegion l.point).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  cases path with
  | early r => exact r.frame room p work stack
  | clear eq h r =>
    apply r.frame
    rintro (hit | ⟨j,_,hit⟩)
    · exact stack hit
    · exact (h.inside j hit).elim work (point eq)

theorem Service.retained (path : Service l base i s e t) : Retained s.mem t.mem := by
  cases path with
  | early r => exact r.retained
  | clear _ _ r => exact linked_retained r.path

#print axioms Request.early
#print axioms Request.clear
#print axioms Request.pair
#print axioms Service.resumed
#print axioms Service.frame
#print axioms Service.retained

end Crypto.BlsHashToG2Point.ARM64.Stages
