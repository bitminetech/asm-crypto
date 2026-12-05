import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.KzgRootsOfUnity.ARMLinked
import Proofs.KzgRootsOfUnity.ARMGenerator
import Proofs.KzgFrPow.ARMPublicBody

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def generatorCallState (s : State) := execute fromU64Call s

def powerArgs (s : State) : State :=
  let operand := s.sp + 32#64
  (((s.writeReg64 .x0 operand).writeReg64 .x1 operand).writeReg64 .x2 s.sp).setPC (s.pc + 12#64)

def powerCallState (s : State) := execute powerCall (powerArgs s)

theorem from_u64_site {base : Word} {s : State} (pc : s.pc = base + BitVec.ofNat 64 arm64FromU64Call)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation fromU64Call s] (generatorCallState s) ∧
    (generatorCallState s).pc = fromU64Base base ∧ (generatorCallState s).readReg64 .lr = base + 0x80#64 := by
  refine ⟨wrapper_step pc (by decide) fragment_starts.2.2.2.1 loaded live (.call _) live, ?_, ?_⟩
  · change s.pc + BitVec.ofInt 64 (arm64FromU64Delta - arm64FromU64Call) = _
    rw [pc, fromU64Base, BitVec.add_assoc]
    rfl
  · rw [generatorCallState, fromU64Call, Crypto.Poly1305.ARM64.call_state]
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl

theorem prepare_power_effect (s : State) : runDecoded preparePower s = powerArgs s := by
  simp [preparePower, powerArgs, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    addWithCarry64_add, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg,
    BitVec.add_assoc]

def powerCallTrace (s : State) : List InstructionObservation :=
  Crypto.HMACSHA256.ARM64.decodedEvents preparePower s ++ [instructionObservation powerCall (powerArgs s)]

theorem power_site {base : Word} {s : State} (pc : s.pc = base + 0x80#64)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (powerCallTrace s) (powerCallState s) ∧
    (powerCallState s).pc = powerBase base ∧ (powerCallState s).readReg64 .lr = base + 0x90#64 := by
  let ready := powerArgs s
  have effect := prepare_power_effect s
  have readyLive : (runDecoded preparePower s).status = .Running := by rw [effect]; exact live
  obtain ⟨events, preparation⟩ := fragment_replay fragment_starts.2.2.2.2.1 pc loaded readyLive
  rw [preparation.decoded_events, effect] at preparation
  have prep := replay_linked (imageAt := imageAt base) (routine := Code.roots) preparation
    (checkStraightLine_permitted fragment_starts.2.2.2.2.1)
  have placed : ready.pc = base + BitVec.ofNat 64 arm64PowerCall := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branch := wrapper_step placed (by decide) fragment_starts.2.2.2.2.2.1 (prep.keeps_code loaded) live
    (.call _) live
  refine ⟨prep.append branch, ?_, ?_⟩
  · change ready.pc + BitVec.ofInt 64 (arm64PowerDelta - arm64PowerCall) = _
    rw [placed, powerBase, BitVec.add_assoc]
    rfl
  · rw [powerCallState, powerCall, Crypto.Poly1305.ARM64.call_state]
    change ready.pc + 4#64 = _
    rw [placed, BitVec.add_assoc]
    rfl

theorem pow_from_generator {base : Word} {s : State} {order : Nat}
    (arguments : Crypto.Kzg.FrInverse.ARM64.PowerInputs (powerAnchor base) s
      (ExponentWords.ofNat (exponent order)))
    (initial : (readLimbs s.mem (s.readReg64 .x1)).value = encodeValue generator)
    (bounded : exponent order < 2 ^ 256) :
    let out := Crypto.Kzg.FrPow.ARM64.powerSerial (ExponentWords.ofNat (exponent order)) s
    (∃ events, LinkedExecution (imageAt base) s events out) ∧
      Crypto.Kzg.FrInverse.ARM64.PowerResult (powerAnchor base) s out (encodeValue (root order)) := by
  have result := Crypto.Kzg.FrPow.ARM64.serial_result arguments bounded
  have expected : Crypto.Kzg.FrPow.ARM64.answer (ExponentWords.ofNat (exponent order)) s =
      encodeValue (root order) := by
    rw [Crypto.Kzg.FrPow.ARM64.answer, initial, decode_encodeValue]
    rfl
  rw [expected] at result
  obtain ⟨events, path⟩ := result.path
  exact ⟨⟨events, lift_power path⟩, result⟩

end Crypto.Kzg.RootsOfUnity.ARM64
