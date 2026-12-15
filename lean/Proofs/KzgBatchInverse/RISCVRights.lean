import Proofs.KzgBatchInverse.RISCVLatch
import Proofs.KzgBatchInverse.Transport

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)




open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
variable {c : Context} {s : CPU} {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) :
    (Access.read (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ _ z.valid (fun p hit => h.read p (z.readable p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.dest.Contains p)
    (j : Nat) (hj : j < 4) :
    (Access.write (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_write _ _ z.valid (fun p hit => h.write p (sub p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end Crypto.Kzg.BatchInverse.RISCV64
