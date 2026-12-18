import Proofs.BlsHashToG2Point.X86Retain
import Proofs.BlsHashToG2Point.X86ClearInstall
import Proofs.BlsHashToG2Point.X86ClearRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]

open Crypto.HMACSHA256 (stackRegion)

def installed (l : Layout) (base : BitVec 64) (auth : Authority) (s : Cpu) (i : Phase) : Prop :=
  if i = .clear then Clear.Placement l base auth s else placed l base auth s i

structure Request (l : Layout) (base : BitVec 64) (auth : Authority) (i : Phase) (s : Cpu) : Prop where
  resources : Entry l base auth s
  install : installed l base auth s i
  operands : i.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)
  data : i.Data l (byteView s.mem)

inductive Service (l : Layout) (base : BitVec 64) (auth : Authority) (i : Phase) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  | early (r : Route l base auth s e t)
  | clear (eq : i = .clear) (h : ClearCall.Setup l base auth s)
      (run : ClearCall.Run h e t)

structure Served (l : Layout) (base : BitVec 64) (auth : Authority) (i : Phase) (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  path : Service l base auth i s e t
  effect : i.Effect l (byteView s.mem) (byteView t.mem) (t.regs.get .rax)

def callBound (i : Phase) : Nat := stageBound i + BlsClearCofactor.X86_64.stepsBound

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s t : Cpu} {i : Phase} {e : List Event}

theorem Request.early (a : Request l base auth i s) (other : i ≠ .clear) :
    Started l base auth i s := by
  have p := a.install
  rw [installed,if_neg other] at p
  exact ⟨a.resources,p,a.operands,a.data⟩

theorem Request.clear (a : Request l base auth .clear s) : ClearCall.Setup l base auth s := by
  have p := a.install
  rw [installed,if_pos rfl] at p
  exact Clear.clear a.resources p a.operands a.data.input

theorem Request.pair (a : Request l base auth i s) (b : Request l base auth i t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp))
    : ∃ u v e, e.length ≤ callBound i ∧ Served l base auth i s e u ∧ Served l base auth i t e v := by
  by_cases last : i = .clear
  · subst i
    obtain ⟨u,v,log,bound,p,q⟩ := ClearCall.pair a.clear b.clear sp link
    exact ⟨u,v,log,Nat.le_trans bound (Nat.le_add_left _ _),
      ⟨.clear rfl a.clear p,p.result⟩,⟨.clear rfl b.clear q,q.result⟩⟩
  obtain ⟨u,v,log,bound,p,q⟩ := Started.pair (a.early last) (b.early last) sp link
  exact ⟨u,v,log,Nat.le_trans bound (Nat.le_add_right _ _),
    ⟨.early p.route,p.effect⟩,⟨.early q.route,q.effect⟩⟩

theorem Service.resumed (path : Service l base auth i s e t) : Resumed s t := by
  cases path with
  | early r => exact r.resumed
  | clear _ _ r =>
    have a := r.complete
    exact ⟨a.pc,a.stack,a.saved 0,a.saved 1,a.live,a.path.platform⟩

theorem Service.frame (room : Room l (s.regs.get .rsp) 2744) (path : Service l base auth i s e t)
    (p : BitVec 64) (work : ¬l.work.Contains p) (stack : ¬(stackRegion (s.regs.get .rsp) 2744).Contains p)
    (point : i = .clear → ¬(BlsG2Double.pointRegion l.point).Contains p) :
    t.mem.read p = s.mem.read p := by
  cases path with
  | early r => exact r.outside room p work stack
  | clear eq h r =>
    apply r.complete.frame
    rintro (hit | ⟨j,_,hit⟩)
    · exact stack hit
    · exact (h.inside j hit).elim work (point eq)

#print axioms Request.early
#print axioms Request.clear
#print axioms Request.pair
#print axioms Service.resumed
#print axioms Service.frame

end Crypto.BlsHashToG2Point.X86_64.Stages
