import Proofs.BlsFp12CyclotomicSquareStandard.ARMMultiply
import Proofs.BlsFp2AddStandard.ARMResult
import Proofs.BlsFp2SubStandard.ARMResult

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp12CyclotomicSquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem nested_space {base : Word} (c : Invocation base) {s : Arm64.State}
    (pointers : Pointers c.cpu s) : 1168 ≤ s.sp.toNat := by
  rw [pointers.work]
  change 1168 ≤ (c.cpu.sp - 576#64).toNat
  have room : 1744 ≤ c.cpu.sp.toNat := c.stackAvailable
  have endpoint := Crypto.HMACSHA256.frame_base_end c.cpu.sp 576 (by omega)
  omega

theorem scalar_pool_held (base : Word) (op : ScalarOp)
    (p : Word) (h : (scalarPool base op).Contains p) : constantMember base p :=
  .inr (.inr ⟨op, h⟩)

theorem current_modulus {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context base c.cpu s) (op : ScalarOp) :
    Crypto.BlsFpNeg.ARM64.readWords s.mem (scalarPool base op).base = Crypto.BlsFpNeg.modulusWords := by
  apply Eq.trans _ (c.scalarModuli op)
  have fit : 48 ≤ (scalarPool base op).bytes := by
    cases op
    · exact Nat.le_refl 48
    · exact Nat.le_refl 48
  have valid : (⟨(scalarPool base op).base, 48⟩ : Region).Valid := by
    have bound := c.scalarPoolValid op
    change (scalarPool base op).base.toNat + (scalarPool base op).bytes ≤ 2^64 at bound
    change (scalarPool base op).base.toNat + 48 ≤ 2^64
    omega
  apply Crypto.BlsFp2Mul.read_field_agree _ valid
  intro p h
  apply ctx.constants p ∘ scalar_pool_held base op p
  change (scalarPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (scalarPool base op).base.toNat + 48 at h
  change (scalarPool base op).base.toNat ≤ p.toNat ∧ p.toNat < (scalarPool base op).base.toNat + (scalarPool base op).bytes
  omega

theorem keep_platform {s t : Arm64.State} (frame : RegisterFrame nativeSaved s t) :
    RegisterFrame keepPlatform s t := by
  refine ⟨?_, frame.vectors, frame.fpsr, frame.threadPointer⟩
  intro register saved
  apply frame.regs register
  have bound : 18 ≤ register.toNat ∧ register.toNat ≤ 29 := by
    simpa [keepPlatform] using saved
  simpa [nativeSaved] using And.intro bound.1 (show register.toNat ≤ 30 by omega)

end Crypto.BlsFp12CyclotomicSquareStandard.ARM64
