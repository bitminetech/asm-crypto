import Proofs.BlsMillerLoop.ARMSweepKeep
import Proofs.BlsMillerLoop.PassFrame

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def remaining (s : Arm64.State) := s.readReg64 .x26

structure OnRow (b : Buffers) (i : Nat) (s : Arm64.State) : Prop where
  position : s.readReg64 .x25 = b.row i
  left : remaining s = BitVec.ofNat 64 (b.count - i)

variable {s t : Arm64.State} {b : Buffers} {k : Stack} {base : Word} {phase : Sweep} {i : Nat}

theorem OnRow.keep (h : OnRow b i s) (c : Carried s t) : OnRow b i t :=
  ⟨c.x25.trans h.position,
    c.x26.trans h.left⟩

theorem Advanced.onRow (h : Advanced phase base b i s t) : OnRow b (i+1) t :=
  ⟨h.row,h.count⟩

theorem Advanced.write (h : Advanced phase base b i s t) :
    CounterWrite k (memory s) (memory t) := by
  rw [h.mem]
  exact fun _ _ => rfl

#print axioms OnRow.keep
#print axioms Advanced.onRow
#print axioms Advanced.write

end Crypto.BlsMillerLoop.ARM64
