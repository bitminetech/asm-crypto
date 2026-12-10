import Proofs.BlsFpSqrt.ARMStandardSquareView
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpMul.ARM64.StandardCall (mulScope imageRegion)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem)

theorem square_read {base : Address} (c : Invocation base) {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events (squareEntry s)) (p : Address)
    (held : (squareScope base s).protected p) (grant : c.cpu.mem.canRead p 1 = true) :
    (narrowedSquare base s).mem.canRead p 1 = true := by
  unfold narrowedSquare
  rw [view_mem, mask_read _ _ _ held]
  exact keep_readable walk p 1 grant

theorem square_write {base : Address} (c : Invocation base) {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events (squareEntry s)) (p : Address)
    (held : (squareScope base s).exclusive p) (grant : c.cpu.mem.canWrite p 1 = true) :
    (narrowedSquare base s).mem.canWrite p 1 = true := by
  unfold narrowedSquare
  rw [view_mem, mask_write _ _ _ held]
  exact keep_writable walk p 1 grant

theorem square_code {base : Address} (c : Invocation base) {s : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events (squareEntry s)) :
    (Crypto.BlsFpMul.ARM64.StandardPublic.program (mulAt base)).CodeLoaded (narrowedSquare base s).mem := by
  unfold narrowedSquare
  rw [view_mem]
  apply narrow_code (walk.keeps_code (c.loaded .multiply))
  intro i bound
  have size (addr : Address) : (Crypto.BlsFpMul.ARM64.StandardPublic.program addr).code.length = 1824 := by
    simpa only [Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage,
      Crypto.HMACSHA256.ARM64.programAt] using product_length
  change i < (Crypto.BlsFpMul.ARM64.StandardPublic.program (mulAt base)).code.length at bound
  change (squareScope base s).protected (mulAt base + BitVec.ofNat 64 i)
  rw [size] at bound
  apply Or.inl
  apply Or.inl
  exact caller_region_contains_offset (imageRegion (mulAt base)) (c.codeValid .multiply) i bound
end Crypto.BlsFpSqrt.ARM64.Standard
