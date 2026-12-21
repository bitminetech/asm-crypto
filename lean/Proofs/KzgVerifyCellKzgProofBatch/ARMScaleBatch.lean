import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleHistory

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u s : State) : Prop where
  pc : s.pc = c.base + 1412#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Scaling.Progress l v y es v.commitments.size s.mem
  live : s.status = .Running

theorem Cursor.done (h : Cursor c l v p y es u i s) (endAt : i = v.commitments.size) :
    Done c l v p y es u (tested s) := by
  subst i
  obtain ⟨keep,mem,pc,_⟩ := h.effect
  rw [if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨pc,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.progress

#print axioms Cursor.done

variable {first other : State}

structure BatchSupply (c : Context) (l : Layout) (v : Input)
    (p : Prefix) (y : Values) (es : Array CosetEvals) (u first : State) : Prop where
  rights : ∀ {i s log}, History c l v p y es u first i s log → i < v.commitments.size →
    Visit c l v p y es u i s ∧ Permit c s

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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
