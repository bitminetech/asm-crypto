import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoops
import Proofs.Poly1305.ARM64Replay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 32000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay)

def image := routineImage arm64Instructions

theorem replay {off : Nat} {ops : List Instr} {base : BitVec 64} {s : State}
    (checked : checkStraightLine image off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : (image base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    Replay (image base) s ops (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨log,run⟩ := fragment_replay (bytes := arm64Instructions) checked pc code live
  have eq : ∀ {t u : State} {xs : List Instr} {ev : List InstructionObservation},
      Replay (image base) t xs ev u → ev = decodedEvents xs t := by
    intro t u xs ev path
    induction path with
    | nil => rfl
    | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl
  rw [← eq run]
  exact run

namespace Loops
theorem checked (l : Loop) :
    checkStraightLine image (armSite l).offset (test l) = true ∧
    checkStraightLine image (armSite l).backOffset (back l) = true := by
  cases l <;> decide +kernel

theorem execute_test (l : Loop) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (armSite l).offset)
    (code : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (image base) s (test l) (decodedEvents (test l) s) (runDecoded (test l) s) :=
  replay (checked l).1 pc code (by rw [branch]; exact live)

theorem execute_back (l : Loop) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (armSite l).backOffset)
    (code : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    Replay (image base) s (back l) (decodedEvents (back l) s) (runDecoded (back l) s) :=
  replay (checked l).2 pc code (by rw [advance]; exact live)

#print axioms checked
#print axioms execute_test
#print axioms execute_back
end Loops
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
