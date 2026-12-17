import Proofs.KzgProofImpl.RISCVInvert
import Proofs.KzgProofImpl.RISCVProbe

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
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

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Kzg.BatchInverse (Stored)

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) :
    (Access.read (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ _ z.valid (fun p hit => h.read p (z.readable p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem denBlock {r : Request} {f : Stack} (h : Layout r f) {i : Nat} (hi : i < 4096) :
    Block r f (slot r.denom i) := (h.blocks hi .den).z.toBlock

end Crypto.Kzg.ProofImpl.RISCV64
