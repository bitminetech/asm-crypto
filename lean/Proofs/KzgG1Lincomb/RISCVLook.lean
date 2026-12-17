import Proofs.KzgG1Lincomb.Buffers
import Proofs.KzgG1Lincomb.RISCVLatch
import Proofs.KzgG1Lincomb.RISCVEnter
import Proofs.KzgG1Lincomb.RISCVRead


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Crypto.Kzg.G1Fft (wordAt Copied HasPoint same_point)
open Crypto.Kzg.BatchInverse (Outside slot)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open EthLib.Cryptography.Bls (G1)

namespace Session
variable {w : Session} {b b' : Bool} {i l off k : Nat} {S T U : States} {a : Family w}


namespace Family
variable (a : Family w) (z : w.Shared)
include z


theorem lookScanDigit (i : Fin w.req.n) (hk : k < 32) (h : ∀ b, w.At b (S b) (.scan k i.val))
    (branch : (if (byte w.vector k i).val ≠ 0 then 172 else 160) = off) :
    ∃ T, a.Travel S T 5 ∧ (∀ b, w.ScanDigitStep b (S b) (T b) off) ∧
      ∀ b, (T b).reg 6#5 = word (byte w.vector k i).val := by
  have base (b : Bool) : (S b).reg 20#5 = w.req.work + 8#64 := (h b).buf
  have cnt (b : Bool) : (S b).reg 22#5 = word i.val := (h b).mark.1
  have win (b : Bool) : (S b).reg 23#5 = word k := (h b).mark.2.1
  have adr (b : Bool) : ((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5) = (w.req.converted i.val).base + word k := by
    rw [base,cnt,win,cursor_shift,converted_base]
    rw [← BitVec.add_assoc,BitVec.add_comm (word _)] <;> rfl
  have read (b : Bool) : ((S b).mem.read8 (((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5))).toNat = (byte w.vector k i).val := by
    rw [adr]
    exact Converted.read (h b).converted i hk
  have rights (b : Bool) : (S b).mem.canRead (((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5)) 1 = true := by
    rw [adr]; exact ready_digit (h b).toCore i.isLt hk
  have zero (b : Bool) : (S b).mem.read8 (((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5)) = 0#8 ↔ (byte w.vector k i).val = 0 := by
    rw [← BitVec.toNat_inj,read] <;> rfl
  let T : States := fun b => execute scanDigit (S b)
  have next (b : Bool) : w.ScanDigitStep b (S b) (T b) off := by
    apply (h b).scanDigit_step z _ (rights b)
    rw [← branch]
    simp only [ne_eq,zero b]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have eq := scanDigit_public ((h false).pcEq (h true).toHere)
    ((base false).trans (base true).symm) ((cnt false).trans (cnt true).symm)
    ((win false).trans (win true).symm)
  refine ⟨T,a.local_path (events := fun b => observations scanDigit (S b))
    (fun b => (next b).path) eq.1 (le_of_eq eq.2),next,?_⟩
  intro b
  rw [(next b).digit,← read b]
  simp [word,← BitVec.toNat_inj]


theorem lookBucketDigit (i : Fin w.req.n) (hk : k < 32) (h : ∀ b, w.At b (S b) (.bucket k i.val))
    (branch : (if (byte w.vector k i).val = 0 then 300 else 248) = off) :
    ∃ T, a.Travel S T 5 ∧ (∀ b, w.BucketDigitStep b (S b) (T b) off) ∧
      ∀ b, (T b).reg 6#5 = word (byte w.vector k i).val := by
  have base (b : Bool) : (S b).reg 20#5 = w.req.work + 8#64 := (h b).buf
  have cnt (b : Bool) : (S b).reg 22#5 = word i.val := (h b).mark.1
  have win (b : Bool) : (S b).reg 23#5 = word k := (h b).mark.2.1
  have adr (b : Bool) : ((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5) = (w.req.converted i.val).base + word k := by
    rw [base,cnt,win,cursor_shift,converted_base]
    rw [← BitVec.add_assoc,BitVec.add_comm (word _)] <;> rfl
  have read (b : Bool) : ((S b).mem.read8 (((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5))).toNat = (byte w.vector k i).val := by
    rw [adr]
    exact Converted.read (h b).converted i hk
  have rights (b : Bool) : (S b).mem.canRead (((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5)) 1 = true := by
    rw [adr]; exact ready_digit (h b).toCore i.isLt hk
  have zero (b : Bool) : (S b).mem.read8 (((S b).reg 22#5 <<< 5) + ((S b).reg 20#5 + (S b).reg 23#5)) = 0#8 ↔ (byte w.vector k i).val = 0 := by
    rw [← BitVec.toNat_inj,read] <;> rfl
  let T : States := fun b => execute bucketDigit (S b)
  have next (b : Bool) : w.BucketDigitStep b (S b) (T b) off := by
    apply (h b).bucketDigit_step z _ (rights b)
    rw [← branch]
    simp only [ne_eq,zero b]
    split <;> rw [BitVec.add_assoc] <;> rfl
  have eq := bucketDigit_public ((h false).pcEq (h true).toHere)
    ((base false).trans (base true).symm) ((cnt false).trans (cnt true).symm)
    ((win false).trans (win true).symm)
  refine ⟨T,a.local_path (events := fun b => observations bucketDigit (S b))
    (fun b => (next b).path) eq.1 (le_of_eq eq.2),next,?_⟩
  intro b
  rw [(next b).digit,← read b]
  simp [word,← BitVec.toNat_inj]

#print axioms lookBucketDigit

end Family
end Session
end Crypto.Kzg.G1Lincomb.RISCV64
