import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsFp6Mul.ARMAddSub
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.BlsFp12CyclotomicSquareStandard.ARM64

open Arm64
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

private theorem saved_index (r : BitVec 5) (bound : 19 ≤ r.toNat ∧ r.toNat ≤ 29) :
    ∃ i : Fin 12, savedRegister i.val = .gpr r := by
  by_cases last : r.toNat = 29
  · have eq : r = 29#5 := BitVec.eq_of_toNat_eq last
    exact ⟨0, by rw [eq]; rfl⟩
  · refine ⟨⟨r.toNat - 17, by omega⟩, ?_⟩
    simp only [savedRegister]
    split <;> try omega
    split <;> try omega
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem register_frame_of_saved {s t : State}
    (aux : RegisterFrame (fun n => n == 18) s t)
    (savedWords : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform s t := by
  refine ⟨?_, aux.vectors, aux.fpsr, aux.threadPointer⟩
  intro r held
  have bounds : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true held
  by_cases first : r.toNat = 18
  · exact aux.regs r (beq_iff_eq.mpr first)
  · obtain ⟨i, eq⟩ := saved_index r ⟨by omega, bounds.2⟩
    rw [← eq]
    exact savedWords i

end Crypto.BlsFp12CyclotomicSquareStandard.ARM64
