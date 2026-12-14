import Proofs.BlsFp12Frobenius.ARMNegateInputs
import Proofs.Poly1305.ARM64LinkedPermissions
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsFp12Frobenius.ARM64
open Crypto.ARM64.Imported Crypto.Poly1305.ARM64 Crypto.HMACSHA256.ARM64
theorem observed {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Replay image s code seen out) : seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

end Crypto.BlsFp12Frobenius.ARM64

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave fragment_replay checkStraightLine localInstruction)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

inductive Fragment where
  | capture | addresses | copy | prepareNegate | prepareMultiply | count | leave
  deriving DecidableEq

def Fragment.ops : Fragment → List Arm64.Instr
  | .capture => Crypto.BlsFp12Frobenius.ARM64.capture
  | .addresses => Crypto.BlsFp12Frobenius.ARM64.addresses
  | .copy => Crypto.BlsFp12Frobenius.ARM64.copy
  | .prepareNegate => readyNegate
  | .prepareMultiply => readyMultiply
  | .count => Crypto.BlsFp12Frobenius.ARM64.count
  | .leave => callerLeave 96

def Fragment.offset : Fragment → Nat
  | .capture => 0
  | .addresses => 48
  | .copy => 72
  | .prepareNegate => 96
  | .prepareMultiply => 108
  | .count => 128
  | .leave => 140

set_option maxRecDepth 15000 in
theorem fragment_image (f : Fragment) :
    checkStraightLine (Image.wrapper.program) f.offset f.ops = true := by
  cases f <;> decide +kernel

set_option maxRecDepth 15000 in
theorem fragment_local (f : Fragment) : f.ops.all localInstruction = true := by
  cases f <;> decide +kernel

set_option maxRecDepth 15000 in
theorem fragment_platform (f : Fragment) :
    f.ops.all (Crypto.AES128CTR.ARM64.preservesRegisters platformRegister) = true := by
  cases f <;> decide +kernel

theorem fragment_execution {base : Word} {s : Arm64.State} (f : Fragment)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset)
    (placed : (Image.wrapper.program base).CodeLoaded s.mem)
    (running : (runDecoded f.ops s).status = .Running) :
    ∃ events, LinkedExecution base s events (runDecoded f.ops s) ∧ events.length = f.ops.length ∧
      events = decodedEvents f.ops s := by
  obtain ⟨events, replay⟩ := fragment_replay (fragment_image f) pc placed running
  exact ⟨events, replay_linked (routine := .wrapper) replay (fragment_local f) (fragment_platform f), replay.event_count, observed replay⟩

set_option maxRecDepth 15000 in
theorem prepare_negate_frame (s : Arm64.State) :
    RegisterFrame nativeSaved s (runDecoded readyNegate s) := by
  apply decoded_register_frame
  decide +kernel

set_option maxRecDepth 15000 in
theorem prepare_multiply_frame (s : Arm64.State) :
    RegisterFrame nativeSaved s (runDecoded readyMultiply s) := by
  apply decoded_register_frame
  decide +kernel

set_option maxRecDepth 15000 in
theorem copy_frame (s : Arm64.State) :
    RegisterFrame (fun r => nativeSaved r || r == 10 || r == 11) s (runDecoded copy s) := by
  apply decoded_register_frame
  decide +kernel

end Crypto.BlsFp12Frobenius.ARM64
