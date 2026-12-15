import Proofs.Secp256k1LiftX.ARMCall

namespace Crypto.Secp256k1.LiftX.ARM64

open Crypto.P256.PointLoad.ARM64 (FieldOp childOffset fieldValue fieldRead)
open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.P256.ModAdd (Words selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 25000
set_option maxHeartbeats 9500000

open Crypto.Secp256k1.PointAdd.ARM64 (fieldRun fieldCode)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)

theorem field_tag (op : FieldOp) (s : State) : (fieldRun op s).readReg64 .x21 = s.readReg64 .x21 := by
  have frame : RegisterFrame nativeSaved s (fieldRun op s) := by
    cases op <;> exact decoded_register_frame _ _ _ (by decide +kernel)
  exact frame.regs 21#5 rfl

theorem leaf_path {base : BitVec 64} (op : FieldOp) (s : State)
    (entry : s.pc = fieldBase base op) (loaded : (imageAt base (.field op)).CodeLoaded s.mem)
    (active : (fieldRun op s).status = .Running) :
    ∃ events, LinkedExecution (imageAt base) s events (fieldRun op s) ∧
      events = Crypto.HMACSHA256.ARM64.decodedEvents (fieldCode op) s := by
  have pc : s.pc = fieldBase base op + BitVec.ofNat 64 0 := by simpa using entry
  cases op with
  | mul =>
    obtain ⟨events, replay⟩ := fragment_replay Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2 pc loaded active
    exact ⟨events, replay_linked (imageAt := imageAt base) (routine := .field .mul) replay
      (checkStraightLine_permitted Crypto.Ed25519.ScalarMul.ARM64.checkedCode.2), replay.decoded_events⟩
  | add =>
    obtain ⟨events, replay⟩ := fragment_replay Crypto.Ed25519.ScalarAdd.ARM64.verified_code.2.1 pc loaded active
    exact ⟨events, replay_linked (imageAt := imageAt base) (routine := .field .add) replay
      (checkStraightLine_permitted Crypto.Ed25519.ScalarAdd.ARM64.verified_code.2.1), replay.decoded_events⟩
  | sub =>
    obtain ⟨events, replay⟩ := fragment_replay Crypto.Secp256k1.ModSub.ARM64.verified_code.2.1 pc loaded active
    exact ⟨events, replay_linked (imageAt := imageAt base) (routine := .field .sub) replay
      (checkStraightLine_permitted Crypto.Secp256k1.ModSub.ARM64.verified_code.2.1), replay.decoded_events⟩

end Crypto.Secp256k1.LiftX.ARM64
