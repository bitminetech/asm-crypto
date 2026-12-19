import Proofs.BlsPairingCheck.Write
import Proofs.BlsMillerLoop.Copy

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copyWords copied_word source_word)
open Crypto.BlsMillerLoop (record Acc)
open EthLib.Cryptography.Bls (Fp12)

variable {l : Layout} {s : Region} {j : Nat} {m n : Arm64.Memory} {answer : Bool}
  {xs : List Pair} {f : Fp12} {ys : List BlsMillerLoop.Pair}

def word (a : Word) (j : Nat) := a + BitVec.ofNat 64 (8*j)

theorem word_next (a : Word) (j : Nat) : word a j + 8#64 = word a (j+1) := by
  simp only [word,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem Frame.copy_dst (v : Frame l s) (h : j < 72) :
    Window ⟨word l.work j,8⟩ l.scratch :=
  v.work_window.part (8*j) 8 (by change _ ≤ 4608;omega) (by decide) (by omega)

theorem Frame.copy_src (v : Frame l s) (h : j < 72) :
    Window ⟨word l.temp j,8⟩ l.scratch :=
  (v.work_window.part 576 576 (by change _ ≤ 4608;decide) (by decide) (by decide)).part
    (8*j) 8 (by change _ ≤ 576;omega) (by decide) (by omega)

def transfer (l : Layout) (m : Arm64.Memory) (j : Nat) : Arm64.Memory :=
  m.write64 (word l.work j) (m.read64 (word l.temp j))

theorem transfer_next (v : Frame l s) (h : j < 72) (m : Arm64.Memory) :
    transfer l (copyWords m l.work l.temp j) j = copyWords m l.work l.temp (j+1) := by
  unfold transfer word
  rw [source_word m l.work l.temp j j 72 v.acc v.temp (.inr v.acc_temp) (le_refl j) h]
  rfl

theorem Scan.copied (scan : Scan l answer xs m f ys)
    (acc : Acc n l.temp (flush f ys)) :
    Scan l answer xs (copyWords n l.work l.temp 72) (flush f ys) [] := by
  refine ⟨scan.balance.commit,acc.transfer ?_,fun _ h => by simp at h⟩
  intro i
  exact copied_word n _ _ 72 i.val i.isLt (by decide)

theorem finished_copy : ∀ i : Fin 72,
    (BitVec.ofNat 64 (8 * i.val) + 8#64 = 576#64 ↔ i.val+1 = 72) := by
  decide +kernel

#print axioms word_next
#print axioms Frame.copy_dst
#print axioms Frame.copy_src
#print axioms transfer_next
#print axioms Scan.copied
#print axioms finished_copy

end Crypto.BlsPairingCheck
