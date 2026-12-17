import Proofs.BlsG2Uncompress.RISCVArithmeticFrame
import Proofs.BlsFp2NegStandard.RISCVEqual
import Proofs.BlsG2Neg.ARM64Serial

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2NegStandard.RISCV64
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.BlsG2Neg.ARM64 (writeCoordinate writeCoordinate_outside)
open Crypto.AES128CTR.RISCV64 (observations_length)

theorem neg_path_stable (path : Path a s events t) : Stable s t := by
  induction path with
  | nil => exact .refl _
  | segment _ first _ ih => exact (linked_stable first).trans ih

theorem neg_length (s : CPU) : (observation s).length = 175 := by
  simp only [observation, List.length_append, observations_length]
  decide +kernel

structure NegCall (s t : CPU) : Prop extends ArithmeticFrame s t (scopeAt s) where
  path : Path s s (observation s) t
  value : (readFp2 t.mem (s.reg 11#5)).bytes =
    packed (BlsFp2NegStandard.reference (readFp2 s.mem (s.reg 10#5)).bytes)

theorem run_neg (boundary : Boundary s) (placed : Placed s s) (perms : Permissions s s) :
    NegCall s (Crypto.BlsFp2NegStandard.RISCV64.execute s) := by
  have path := run boundary placed perms
  have result := serial s boundary
  refine ⟨arithmetic_frame (neg_path_stable path) result.pc result.statusCode result.stack result.restored
    ⟨result.fixed 3 (by decide), result.fixed 4 (by decide)⟩ ?_, path, ?_⟩
  · intro p away
    have dst : ¬(destination s).Contains p := fun hit => away (.inl hit)
    have spill : ¬(stack s).Contains p := fun hit => away (.inr hit)
    rw [result.memory]
    change (writeCoordinate (reservedMemory s) (s.reg 11#5) (subtracted s)).cells p = _
    rw [writeCoordinate_outside _ boundary.dstValid dst]
    have outside := Crypto.ARM64.Imported.caller_outside_delta _ boundary.stackValid p spill
    change 112 ≤ (p - Crypto.Poly1305.RISCV64.savedBase s).toNat at outside
    unfold reservedMemory
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (by omega)
  · rw [result.memory]
    have out : readFp2 (resultMemory s) (s.reg 11#5) = subtracted s := serial_words s
    rw [out]
    exact bytes_of_values (BlsFp2NegStandard.coefficients_reference _ boundary.canonicalLeft)

#print axioms neg_path_stable
#print axioms neg_length
#print axioms run_neg

end Crypto.BlsG2Uncompress.RISCV64
