import Proofs.KzgProofImpl.ARMInvert
import Proofs.KzgProofImpl.ARMProbe

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Kzg.BatchInverse (Stored)

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b) : ReadBlock s.mem b.base := by
  have f := caller_region_read s.mem b z.valid (fun p hit => h.read p (z.readable p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩

theorem denBlock {r : Request} {f : Stack} (h : Layout r f) {i : Nat} (hi : i < 4096) :
    Block r f (slot r.denom i) := (h.blocks hi .den).z.toBlock

end Crypto.Kzg.ProofImpl.ARM64
