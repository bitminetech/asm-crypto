import Proofs.Secp256k1PointAffine.ARMPrepare

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted call_state)

def powerArgumentsRun (s : State) : State := runDecoded powerArguments s

def enteredPower (s : State) : State := runDecoded [powerJump] (powerArgumentsRun s)

def powerEntryEvents (s : State) : List InstructionObservation :=
  decodedEvents powerArguments s ++ [instructionObservation powerJump (powerArgumentsRun s)]

structure PowerEntry (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = powerBase base
  link : t.readReg64 .lr = base + 64#64
  output : t.readReg64 .x3 = s.sp
  input : t.readReg64 .x0 = s.readReg64 .x20 + 64#64
  exponent : t.readReg64 .x1 = base + 0x720#64
  modulus : t.readReg64 .x2 = s.readReg64 .x21
  frame : FrameRegisters s t
  memory : t.mem = s.mem
  live : t.status = .Running

set_option maxHeartbeats 5000000 in
theorem enter_power {base : BitVec 64} (s : State) (pc : s.pc = base + 44#64)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (powerEntryEvents s) (enteredPower s) ∧
      PowerEntry base s (enteredPower s) := by
  have args : PowerPrepared s (powerArgumentsRun s) := prepare_power s
  have atCall : (powerArgumentsRun s).pc = base + BitVec.ofNat 64 60 := by
    rw [args.pc, pc, BitVec.add_assoc]
    rfl
  have ready : (imageAt base .wrapper).CodeLoaded (powerArgumentsRun s).mem := by
    rw [args.memory]
    exact loaded
  obtain ⟨trace, path⟩ := fragment_replay frame_checked.2.2.1 pc loaded (args.live.trans live)
  have path' : LinkedExecution (imageAt base) s (decodedEvents powerArguments s) (powerArgumentsRun s) :=
    path.decoded_events ▸ replay_linked (imageAt := imageAt base) (routine := Image.wrapper) path
      (checkStraightLine_permitted frame_checked.2.2.1)
  have branch := linked_call atCall (by decide) (args.live.trans live) ready frame_checked.2.2.2.1
  have effect : enteredPower s =
      ((powerArgumentsRun s).writeReg64 .lr ((powerArgumentsRun s).pc + 4#64)).setPC
        ((powerArgumentsRun s).pc + 84#64) := call_state _ _
  have kept (r : BitVec 5) (neq : r ≠ 30#5) :
      (enteredPower s).readReg64 (.gpr r) = (powerArgumentsRun s).readReg64 (.gpr r) := by
    rw [effect]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, neq]
  refine ⟨path'.append branch, ?_, ?_, (kept 3 (by decide)).trans args.output,
    (kept 0 (by decide)).trans args.input, ?_, (kept 2 (by decide)).trans args.modulus,
    ⟨args.frame.stack, (kept 20 (by decide)).trans args.frame.input,
      (kept 19 (by decide)).trans args.frame.output, (kept 21 (by decide)).trans args.frame.modulus,
      (kept 23 (by decide)).trans args.frame.x23,
      (kept 24 (by decide)).trans args.frame.x24,
      (kept 25 (by decide)).trans args.frame.x25,
      (kept 26 (by decide)).trans args.frame.x26,
      (kept 27 (by decide)).trans args.frame.x27,
      (kept 28 (by decide)).trans args.frame.x28⟩,
    args.memory, args.live.trans live⟩
  · change (powerArgumentsRun s).pc + 84#64 = powerBase base
    rw [atCall, BitVec.add_assoc]
    rfl
  · rw [effect]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, atCall, BitVec.add_assoc]
  · have same : (enteredPower s).readReg64 .x1 = (powerArgumentsRun s).readReg64 .x1 := kept 1 (by decide)
    rw [same, args.exponent, pc, BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.PointAffine.ARM64
