import Proofs.KzgQuotientInDomain.ARMAdmission
import Proofs.KzgQuotientInDomain.Window
import Proofs.KzgBatchInverse.ARMLocal
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable def masked (d : BatchInverse.ARM64.Context) : BatchInverse.ARM64.Context :=
  ⟨Crypto.BlsFp12Mul.ARM64.view (window d.frame d.req) d.entry⟩

variable {d : BatchInverse.ARM64.Context}

theorem masked_req (d : BatchInverse.ARM64.Context) : (masked d).req = d.req := by
  unfold BatchInverse.ARM64.Context.req BatchInverse.ARM64.request
  simp only [BatchInverse.Request.read,BatchInverse.ARM64.args,masked,Crypto.BlsFp12Mul.ARM64.view_mem,
    Crypto.BlsFp12Mul.ARM64.view_reg,restricted_read64]

theorem masked_mem (d : BatchInverse.ARM64.Context) :
    (masked d).entry.mem = restrictMem (window d.frame d.req) d.entry.mem := rfl

theorem masked_tables (h : BatchInverse.ARM64.Ready d d.entry) :
    BatchInverse.ARM64.Inversion.Constants d.frame d.inv (masked d).entry := by
  have u := h.tables
  exact {
    invCode := Crypto.BlsFp12Mul.ARM64.code_view (sc := (window d.frame d.req)) u.invCode (fun _ _ => held _ _ _)
    invExtent := u.invExtent
    invAway := u.invAway
    code := Crypto.BlsFp12Mul.ARM64.code_view (sc := (window d.frame d.req)) u.code (fun _ _ => held _ _ _)
    multiply := Crypto.BlsFp12Mul.ARM64.code_view (sc := (window d.frame d.req)) u.multiply (fun _ _ => held _ _ _)
    exponentAligned := u.exponentAligned
    codeValid := u.codeValid
    multiplyValid := u.multiplyValid
    constantsValid := u.constantsValid
    constantsAligned := u.constantsAligned
    oneValid := u.oneValid
    exponentValid := u.exponentValid
    readExponent := fun p hp => (window_read (f := d.frame) (r := d.req)).trans (u.readExponent p hp)
    readOne := fun p hp => (window_read (f := d.frame) (r := d.req)).trans (u.readOne p hp)
    readConstants := fun p hp => (window_read (f := d.frame) (r := d.req)).trans (u.readConstants p hp)
    oneValue := by rw [masked_mem,window_limbs];exact u.oneValue
    constantsValue := by rw [masked_mem,window_limbs];exact u.constantsValue
    inverseValue := by rw [masked_mem,restricted_read64];exact u.inverseValue
    codeAway := u.codeAway
    mulAway := u.mulAway
    poolAway := u.poolAway
    oneAway := u.oneAway
    expAway := u.expAway
    literal := by rw [masked_mem,window_limbs];exact u.literal
  }

theorem masked_ready (h : BatchInverse.ARM64.Ready d d.entry) :
    BatchInverse.ARM64.Ready (masked d) (masked d).entry := by
  refine ⟨?_,masked_tables h,?_,h.aligned,?_,?_,?_⟩
  · rw [masked_req];exact h.layout
  · rw [masked_req];exact h.apart
  · exact Crypto.BlsFp12Mul.ARM64.code_view (sc := (window d.frame d.req)) h.code (fun _ _ => held _ _ _)
  · intro p hp
    rw [masked_req] at hp
    exact (window_read (f := d.frame) (r := d.req)).trans (h.read p hp)
  · intro p hp
    rw [masked_req] at hp
    exact (window_write (f := d.frame) (r := d.req) hp).trans (h.write p hp)

end Crypto.Kzg.QuotientInDomain.ARM64
