import Proofs.KzgBatchInverse.ARMLatch
import Proofs.KzgBatchInverse.Transport

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)




open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
variable {c : Context} {s : State} {b : Region}

open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b) : ReadBlock s.mem b.base := by
  have f := caller_region_read s.mem b z.valid (fun p hit => h.read p (z.readable p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.dest.Contains p) : WriteBlock s.mem b.base := by
  have f := caller_region_write s.mem b z.valid (fun p hit => h.write p (sub p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩

end Crypto.Kzg.BatchInverse.ARM64
