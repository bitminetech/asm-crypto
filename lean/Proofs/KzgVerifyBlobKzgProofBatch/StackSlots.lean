import Proofs.KzgVerifyBlobKzgProofBatch.CallerData
import Proofs.ARM64.ImportedZeroPad
import Proofs.HMACSHA256.ARM64Memory

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords)

theorem same (m : Arm64.Memory) (a v : Address) : (m.write64 a v).read64 a = v := by
  simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    writeWords_word m a (fun _ => v) 1 0 (by decide) (by decide)

theorem other (m : Arm64.Memory) (p a b v : Address)
    (different : ∀ i : Fin 8, 8 ≤ (b + BitVec.ofNat 64 i.val - a).toNat) :
    (m.write64 (p + a) v).read64 (p + b) = m.read64 (p + b) := by
  apply read64_eq_of_cells
  intro i
  apply write64_cells_outside
  have eq : p + b + BitVec.ofNat 64 i.val - (p + a) = b + BitVec.ofNat 64 i.val - a := by
    bv_omega
  rw [eq]
  exact different i

def Preserved (p : Address) (size : Nat) (m n : Arm64.Memory) :=
  ∀ q, size ≤ (q - p).toNat → n.cells q = m.cells q

variable {p : Address} {size : Nat} {m n : Arm64.Memory}

theorem Preserved.write (h : Preserved p size m n) (off value : Address)
    (fits : off.toNat + 8 ≤ size) :
    Preserved p size m (n.write64 (p + off) value) := by
  intro q away
  refine (write64_cells_outside _ _ _ _ ?_).trans (h q away)
  rw [show q - (p + off) = q - p - off by bv_omega]
  rw [BitVec.toNat_sub]
  have := (q - p).isLt
  omega

theorem Preserved.outside (h : Preserved p size m n) (valid : (⟨p,size⟩ : Region).Valid)
    (q : Address) (miss : ¬(⟨p,size⟩ : Region).Contains q) : n.cells q = m.cells q := by
  apply h
  change p.toNat + size ≤ 2^64 at valid
  change ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + size) at miss
  rw [BitVec.toNat_sub]
  have := q.isLt
  omega

#print axioms Preserved.outside
#print axioms same
#print axioms other
#print axioms Preserved.write
end Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots
