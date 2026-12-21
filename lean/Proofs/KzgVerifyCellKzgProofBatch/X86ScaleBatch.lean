import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleHistory

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u s : Cpu) : Prop where
  pc : s.rip = c.base + 1759#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Scaling.Progress l v y es v.commitments.size (byteView s.mem)
  live : s.ms = none

theorem Cursor.done (h : Cursor c l v p y es u i s) (endAt : i = v.commitments.size) (a : Test c s) :
    Done c l v p y es u (tested s) := by
  subst i
  obtain ⟨keep,mem,pc,_⟩ := h.effect a
  rw [if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨pc,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,keep.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.progress

#print axioms Cursor.done

variable {first other : Cpu}

structure BatchSupply (c : Context) (l : Layout) (v : Input)
    (p : Prefix) (y : Values) (es : Array CosetEvals) (u first : Cpu) : Prop where
  rights : ∀ {i s log}, History c l v p y es u first i s log → i < v.commitments.size →
    Visit c l v p y es u i s ∧ Permit c s
  last : ∀ {s log}, History c l v p y es u first v.commitments.size s log → Test c s

theorem BatchSupply.prefix (d : BatchSupply c l v p y es u first)
    (e : BatchSupply c l v p y es w other) (same : stack u = stack w)
    (left : Cursor c l v p y es u 0 first) (right : Cursor c l v p y es w 0 other)
    (n : Nat) (bound : n ≤ v.commitments.size) :
    ∃ log m z, History c l v p y es u first n m log ∧
      History c l v p y es w other n z log := by
  induction n with
  | zero => exact ⟨_,_,_,.start left,.start right⟩
  | succ n ih =>
    obtain ⟨prior,s,t,h,g⟩ := ih (Nat.le_of_succ_le bound)
    obtain ⟨first,f⟩ := d.rights h bound
    obtain ⟨second,z⟩ := e.rights g bound
    obtain ⟨log,L,R⟩ := f.paired z first second same
    exact ⟨_,_,_,.step h L,.step g R⟩

#print axioms BatchSupply.prefix
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
