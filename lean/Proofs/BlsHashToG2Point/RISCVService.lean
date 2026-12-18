import Proofs.BlsHashToG2Point.RISCVRetain
import Proofs.BlsHashToG2Point.RISCVClearInstall
import Proofs.BlsHashToG2Point.RISCVClearRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)

open Crypto.HMACSHA256 (stackRegion)

def installed (l : Layout) (base : BitVec 64) (sc : BorrowScope) (s : CPU) (i : Phase) : Prop :=
  if i = .clear then Clear.Placement l base s else placed l base sc s i

structure Request (l : Layout) (base : BitVec 64) (sc : BorrowScope) (i : Phase) (s : CPU) : Prop where
  resources : Entry l base s
  install : installed l base sc s i
  operands : i.Operands l (s.reg 10) (s.reg 11) (s.reg 12)
  data : i.Data l s.mem

inductive Service (l : Layout) (base : BitVec 64) (sc : BorrowScope) (i : Phase) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  | early (r : Route l base sc s e t)
  | clear (eq : i = .clear) (h : ClearCall.Setup l base s)
      (env : (ClearCall.invoke h).Environment) (run : ClearCall.Run h env e t)

structure Served (l : Layout) (base : BitVec 64) (sc : BorrowScope) (i : Phase) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  path : Service l base sc i s e t
  effect : i.Effect l s.mem t.mem (t.reg 10#5)

def callBound (i : Phase) : Nat := stageBound i + BlsClearCofactor.RISCV64.stepsBound

variable {l : Layout} {base : BitVec 64} {sc : BorrowScope} {s t : CPU} {i : Phase} {e : List (List Access)}

theorem Request.early (a : Request l base sc i s) (other : i ≠ .clear) :
    Started l base sc i s := by
  have p := a.install
  rw [installed,if_neg other] at p
  exact ⟨a.resources,p,a.operands,a.data⟩

theorem Request.clear (a : Request l base sc .clear s) : ClearCall.Setup l base s := by
  have p := a.install
  rw [installed,if_pos rfl] at p
  exact Clear.clear a.resources p a.operands a.data.input

theorem Request.pair (a : Request l base sc i s) (b : Request l base sc i t)
    (sp : s.reg 2 = t.reg 2) (link : s.reg 1 = t.reg 1)

    (ea : i = .clear → ∀ h : ClearCall.Setup l base s, Nonempty (ClearCall.invoke h).Environment)
    (eb : i = .clear → ∀ h : ClearCall.Setup l base t, Nonempty (ClearCall.invoke h).Environment)
    : ∃ u v e, e.length ≤ callBound i ∧ Served l base sc i s e u ∧ Served l base sc i t e v := by
  by_cases last : i = .clear
  · subst i
    obtain ⟨x⟩ := ea rfl a.clear
    obtain ⟨y⟩ := eb rfl b.clear
    obtain ⟨u,v,log,bound,p,q⟩ := ClearCall.pair a.clear b.clear x y sp link
    exact ⟨u,v,log,Nat.le_trans bound (Nat.le_add_left _ _),
      ⟨.clear rfl a.clear x p,p.result⟩,⟨.clear rfl b.clear y q,q.result⟩⟩
  obtain ⟨u,v,log,bound,p,q⟩ := Started.pair (a.early last) (b.early last) sp link
  exact ⟨u,v,log,Nat.le_trans bound (Nat.le_add_right _ _),
    ⟨.early p.route,p.effect⟩,⟨.early q.route,q.effect⟩⟩

theorem Service.resumed (path : Service l base sc i s e t) : Resumed s t := by
  cases path with
  | early r => exact r.resumed
  | clear _ _ _ r =>
    have a := r.complete.caller
    exact ⟨a.pc,a.sp,a.saved 4,a.saved 5,r.complete.platform.1,r.complete.platform.2⟩

theorem Service.frame (room : Room l (s.reg 2) 2976) (path : Service l base sc i s e t)
    (p : BitVec 64) (work : ¬l.work.Contains p) (stack : ¬(stackRegion (s.reg 2) 2976).Contains p)
    (point : i = .clear → ¬(BlsG2Double.pointRegion l.point).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  cases path with
  | early r => exact r.frame room p work stack
  | clear eq h _ r =>
    apply r.complete.frame
    rintro (hit | ⟨j,_,hit⟩)
    · exact stack hit
    · exact (h.inside j hit).elim work (point eq)

#print axioms Request.early
#print axioms Request.clear
#print axioms Request.pair
#print axioms Service.resumed
#print axioms Service.frame

end Crypto.BlsHashToG2Point.RISCV64.Stages
