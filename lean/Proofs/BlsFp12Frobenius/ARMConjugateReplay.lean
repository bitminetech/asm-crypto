import Proofs.BlsFp12Frobenius.ARMConjugateStage

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands)
open Crypto.Poly1305.ARM64 (decodeAt routineImage localInstruction)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ChaCha20.ARM64 (execute)

theorem negate_allowed : BlsFpNeg.ARM64.Standard.Actual.fullCode.all localInstruction = true := by decide +kernel

theorem negate_site :
    decodeAt (routineImage arm64Instructions) arm64NegateOffset = some callNegate := by decide +kernel

theorem multiply_site :
    decodeAt (routineImage arm64Instructions) arm64MultiplyOffset = some callMultiply := by decide +kernel

theorem negate_platform :
    BlsFpNeg.ARM64.Standard.Actual.fullCode.all (Crypto.AES128CTR.ARM64.preservesRegisters platformRegister) = true := by
  decide +kernel

theorem negation_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = negateBase base) (running : s.status = .Running)
    (placed : (Image.negate.program base).CodeLoaded s.mem)
    (ops : Operands (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves s)) (canonical : (readWords s.mem (s.readReg64 .x0)).value < BlsFpNeg.modulus) :
    ∃ events, LinkedExecution base s events (runDecoded BlsFpNeg.ARM64.Standard.Actual.fullCode s) ∧
      events.length = BlsFpNeg.ARM64.Standard.Actual.fullCode.length ∧
      Crypto.Poly1305.ARM64.Replay (Image.negate.program base) s BlsFpNeg.ARM64.Standard.Actual.fullCode events
        (runDecoded BlsFpNeg.ARM64.Standard.Actual.fullCode s) := by
  obtain ⟨observed, replay⟩ := BlsFpNeg.ARM64.Standard.Actual.native_trace pc running placed ops canonical
  exact ⟨observed, replay_linked (routine := .negate) replay negate_allowed negate_platform, replay.event_count, replay⟩

theorem work_lower_outside {base : Word} (c : Invocation base) (m : Arm64.Memory) (low : Words)
    (p : Word) (away : ¬(work c.cpu).Contains p) :
    (writeWords m (scratch c.cpu) low).cells p = m.cells p := by
  apply writeWords_outside
  have distance := caller_outside_delta _ (work_valid c) p away
  rw [work_base] at distance
  exact Nat.le_trans (by decide : 8 * 6 ≤ 96) distance

theorem work_upper_outside {base : Word} (c : Invocation base) (m : Arm64.Memory) (high : Words)
    (p : Word) (away : ¬(work c.cpu).Contains p) :
    (writeWords m (scratch c.cpu + 48#64) high).cells p = m.cells p := by
  let tail := slice (work c.cpu) 48 48
  have valid : tail.Valid := slice_valid _ _ _ (work_valid c) (by change 96 ≤ 96; decide) (by decide)
  have outside : ¬tail.Contains p := fun h => away (slice_inside _ _ _ (work_valid c)
    (by change 96 ≤ 96; decide) (by decide) _ h)
  have distance := caller_outside_delta _ valid p outside
  have addr : tail.base = scratch c.cpu + 48#64 := by
    change (work c.cpu).base + 48#64 = _
    rw [work_base]
  rw [addr] at distance
  exact writeWords_outside _ _ _ _ _ distance

end Crypto.BlsFp12Frobenius.ARM64
