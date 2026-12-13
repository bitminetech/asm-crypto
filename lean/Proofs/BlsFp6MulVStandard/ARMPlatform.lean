import Proofs.BlsFp6MulVStandard.ARMPath

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp2MulNrStandard.ARM64 (run preserved)

def keepsPlatform (r : Nat) : Bool := r == 18

private theorem direct_frame (s : Arm64.State) : RegisterFrame keepsPlatform s (runDecoded [branch] s) := by
  change RegisterFrame keepsPlatform s (Crypto.ChaCha20.ARM64.execute (.bl _) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨fun r held => ?_, rfl, rfl, rfl⟩
  have hr : r = 18#5 := by apply BitVec.eq_of_toNat_eq; exact beq_iff_eq.mp held
  subst r
  rfl

private theorem inner_frame {base : Crypto.X25519.Add.Word}
    (c : Crypto.BlsFp2MulNrStandard.ARM64.Call base) :
    RegisterFrame keepsPlatform c.cpu (Crypto.BlsFp2MulNrStandard.ARM64.finish base c.cpu) := by
  obtain ⟨r, _⟩ := run c
  have inside := preserved c r.lowReady r.highReady
  exact ⟨fun g held => inside.regs g (by
    simp only [keepsPlatform, beq_iff_eq] at held
    simp [Crypto.AES128CTR.ARM64.nativeSaved, held]), inside.vectors, inside.fpsr, inside.threadPointer⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
private theorem invocation_cpu (s : Arm64.State) (i : Invocation s) :
    (childInvocation s i).cpu = childEntry s := rfl

attribute [local irreducible] childInvocation childEntry arguments complete childFinish

theorem platform (s : Arm64.State) (i : Invocation s) :
    RegisterFrame keepsPlatform s (complete (childFinish s)) := by
  have entry : RegisterFrame keepsPlatform s (arguments s) := by
    rw [arguments]
    exact decoded_register_frame _ _ _ (by decide +kernel)
  have nested : RegisterFrame keepsPlatform (childEntry s) (childFinish s) := by
    rw [childFinish]
    have h := inner_frame (childInvocation s i)
    rwa [invocation_cpu] at h
  have tail : RegisterFrame keepsPlatform (childFinish s) (complete (childFinish s)) := by
    rw [← joined_suffix]
    exact decoded_register_frame _ _ _ (by decide +kernel)
  have jump : RegisterFrame keepsPlatform (arguments s) (childEntry s) := by
    rw [childEntry]
    exact direct_frame _
  exact ((entry.trans jump).trans nested).trans tail

#print axioms platform

end Crypto.BlsFp6MulVStandard.ARM64
