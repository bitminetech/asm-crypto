import Proofs.KzgQuotientInDomain.RISCVAdmission
import Proofs.KzgQuotientInDomain.Window
import Proofs.KzgBatchInverse.RISCVLocal
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read8 restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

noncomputable def masked (d : BatchInverse.RISCV64.Context) : BatchInverse.RISCV64.Context :=
  ⟨Crypto.BlsFp6Mul.RISCV64.view (window d.frame d.req) d.entry⟩

variable {d : BatchInverse.RISCV64.Context}

theorem masked_req (d : BatchInverse.RISCV64.Context) : (masked d).req = d.req := by
  unfold BatchInverse.RISCV64.Context.req BatchInverse.RISCV64.request
  simp only [BatchInverse.Request.read,BatchInverse.RISCV64.args,masked,Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.view_register,restricted_read64]

theorem masked_mem (d : BatchInverse.RISCV64.Context) :
    (masked d).entry.mem = restrictMem (window d.frame d.req) d.entry.mem := rfl

theorem read_code {r : BatchInverse.Request} {f : Stack} {m : Arm64.Memory} {p : Address} :
    UInt8.ofBitVec ((restrictMem (window f r) m).read8 p) = UInt8.ofBitVec (m.read8 p) := by
  rw [restricted_read8]

theorem masked_loaded (h : Loaded (BatchInverse.RISCV64.images d.base) d.entry.mem) :
    Loaded (BatchInverse.RISCV64.images d.base) (masked d).entry.mem := by
  refine ⟨fun r i hi => (read_code (f := d.frame) (r := d.req)).trans (h.bytes r i hi),
    fun r i hi => window_readonly (h.readOnly r i hi)⟩

theorem masked_tables (h : BatchInverse.RISCV64.Ready d d.entry) :
    BatchInverse.RISCV64.Inversion.Constants d.frame d.inv (masked d).entry := by
  have u := h.tables
  exact {
    invCode := fun i hi => (read_code (f := d.frame) (r := d.req)).trans (u.invCode i hi)
    invAlign := u.invAlign
    invExtent := u.invExtent
    invAway := u.invAway
    code := ⟨fun i j hi => (read_code (f := d.frame) (r := d.req)).trans (u.code.bytes i j hi),
      fun i j hi => window_readonly (u.code.readOnly i j hi)⟩
    codeValid := u.codeValid
    exec := fun i => (window_exec (f := d.frame) (r := d.req)).trans (u.exec i)
    codeAlignment := u.codeAlignment
    exponentExtent := u.exponentExtent
    exponentAligned := u.exponentAligned
    exponentRead := fun p hp => (window_read (f := d.frame) (r := d.req)).trans (u.exponentRead p hp)
    oneExtent := u.oneExtent
    oneAligned := u.oneAligned
    oneRead := fun p hp => (window_read (f := d.frame) (r := d.req)).trans (u.oneRead p hp)
    oneMatch := by simpa only [masked_mem,Crypto.P256.ModAdd.RISCV64.readLimbs,restricted_read64] using u.oneMatch
    poolExtent := u.poolExtent
    poolAligned := u.poolAligned
    poolRead := fun p hp => (window_read (f := d.frame) (r := d.req)).trans (u.poolRead p hp)
    modulusMatch := by simpa only [masked_mem,Crypto.P256.ModAdd.RISCV64.readLimbs,restricted_read64] using u.modulusMatch
    inverseMatch := by rw [masked_mem,restricted_read64];exact u.inverseMatch
    codeAway := u.codeAway
    poolAway := u.poolAway
    oneAway := u.oneAway
    expAway := u.expAway
    literal := by simpa only [masked_mem,Crypto.P256.ModAdd.RISCV64.readLimbs,restricted_read64] using u.literal
  }

theorem masked_ready (h : BatchInverse.RISCV64.Ready d d.entry) :
    BatchInverse.RISCV64.Ready (masked d) (masked d).entry := by
  refine ⟨?_,masked_tables h,?_,masked_loaded h.code,?_,?_,?_,?_,?_⟩
  · rw [masked_req];exact h.layout
  · rw [masked_req];exact h.apart
  · exact ⟨h.exec.align,(window_exec (f := d.frame) (r := d.req)).trans h.exec.executable⟩
  · exact ⟨h.invExec.align,(window_exec (f := d.frame) (r := d.req)).trans h.invExec.executable⟩
  · intro p hp
    rw [masked_req] at hp
    exact (window_read (f := d.frame) (r := d.req)).trans (h.read p hp)
  · intro p hp
    rw [masked_req] at hp
    exact (window_write (f := d.frame) (r := d.req) hp).trans (h.write p hp)
  · intro i
    rw [masked_mem,restricted_read8]
    exact h.suffix i

end Crypto.Kzg.QuotientInDomain.RISCV64
