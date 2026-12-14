import Proofs.BlsFp12CyclotomicPow.X86Segment
import Proofs.BlsFp12CyclotomicPow.X86Code
import Proofs.BlsFp12Conjugate.X86CopyStep
import Proofs.AES128CTR.X86FrameTrace
import Proofs.AES128CTR.X86PublicFragment

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event ScalarLeaf)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (ctrAccesses ctr_scalar_accesses PublicRegisters checkPublicFragment public_fragment)
open Crypto.BlsFp2Add.X86_64 (lea_reg)

private theorem scalar_observed (s : Cpu) (i : Instr) (scalar : ScalarLeaf i) :
    observed s i = ctrAccesses s i := by
  rw [ctr_scalar_accesses scalar]
  obtain ⟨op, len⟩ := i
  obtain ⟨shape, eq⟩ := scalar
  change op = shape.op at eq
  subst op
  cases shape <;> rfl

theorem scalar_bridge (ops : List Instr) (s : Cpu) (scalar : ∀ i ∈ ops, ScalarLeaf i) :
    observations ops s = Crypto.AES128CTR.X86_64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, Crypto.AES128CTR.X86_64.observations, scalar_observed s i (scalar i (by simp)),
      ih _ (fun j m => scalar j (by simp [m]))]

theorem scalar_public (ops : List Instr) (known : List GPR) {s t : Cpu}
    (scalar : ∀ i ∈ ops, ScalarLeaf i) (check : checkPublicFragment known ops = true)
    (same : PublicRegisters known s t) (left : (execute ops s).ms = none)
    (right : (execute ops t).ms = none) : observations ops s = observations ops t := by
  rw [scalar_bridge ops s scalar, scalar_bridge ops t scalar]
  exact (public_fragment same check left right).1

end Crypto.BlsFp12CyclotomicPow.X86_64
