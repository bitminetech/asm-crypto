import Proofs.KzgRootsOfUnity.ARMShifts
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode frameMem)
open Crypto.Kzg.FrInverse.ARM64 (SaveGrants)
open Crypto.Poly1305.ARM64 (run_append fragment_replay checkStraightLine_permitted)

def locals (s : State) := s.sp - 160#64

def enterState (s : State) : State :=
  let saved := enteredState s 96
  let localState := saved.writeReg64 .sp (locals s)
  (((localState.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1))).setPC (s.pc + 40#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem allocate (s : State) :
    execute (.addSubImm .W64 .SUB .sp .sp 64 false) s = (s.writeReg64 .sp (s.sp - 64#64)).advancePC := by
  have subtract : (AddWithCarry64 s.sp 18446744073709551551#64 true).1 = s.sp - 64#64 := addWithCarry64_sub s.sp 64#64
  simp [execute, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.setPC, State.advancePC, subtract]

theorem enter_effect (s : State) (grants : SaveGrants s) : runDecoded enterCode s = enterState s := by
  have saved : runDecoded (saveCode 96#64) s = enteredState s 96#64 :=
    enter_code s _ grants.aligned grants.saveAligned grants.writes
  rw [enterCode, run_append]
  change runDecoded _ (runDecoded (saveCode 96#64) s) = _
  rw [saved]
  let t := enteredState s 96
  have x0 : t.readReg64 .x0 = s.readReg64 .x0 := by
    simp [t, enteredState, State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x29]
  have x1 : t.readReg64 .x1 = s.readReg64 .x1 := by
    simp [t, enteredState, State.readReg64, State.writeReg64, State.setMem, State.setPC, RegFile.read, RegFile.write, Reg.x1, Reg.x29]
  have stack : t.sp - 64#64 = locals s := by change s.sp - 96#64 - 64#64 = _; rw [BitVec.sub_sub]; rfl
  have pc : t.pc = s.pc + 28#64 := rfl
  change execute (Crypto.X25519.Mul.ARM64.mov .x20 .x1)
    (execute (Crypto.X25519.Mul.ARM64.mov .x19 .x0)
      (execute (.addSubImm .W64 .SUB .sp .sp 64 false) t)) = _
  rw [allocate, stack]
  have first : execute (Crypto.X25519.Mul.ARM64.mov .x19 .x0) ((t.writeReg64 .sp (locals s)).advancePC) =
      (((t.writeReg64 .sp (locals s)).writeReg64 .x19 (t.readReg64 .x0))).setPC (t.pc + 8#64) := by
    simp [execute, Crypto.X25519.Mul.ARM64.mov, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, Reg.x19, Reg.x0, Reg.xzr, BitVec.add_assoc]
  rw [first]
  have second : execute (Crypto.X25519.Mul.ARM64.mov .x20 .x1)
      (((t.writeReg64 .sp (locals s)).writeReg64 .x19 (t.readReg64 .x0)).setPC (t.pc + 8#64)) =
      ((((t.writeReg64 .sp (locals s)).writeReg64 .x19 (t.readReg64 .x0)).writeReg64 .x20 (t.readReg64 .x1))).setPC
        (t.pc + 12#64) := by
    simp [execute, Crypto.X25519.Mul.ARM64.mov, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, Reg.x19, Reg.x20, Reg.x1, Reg.xzr, BitVec.add_assoc]
  rw [second, x0, x1, pc, BitVec.add_assoc]
  rfl

theorem enter_state {s : State} :
    (enterState s).pc = s.pc + 40#64 ∧ (enterState s).sp = locals s ∧
    (enterState s).mem = frameMem s 96 ∧ (enterState s).status = s.status ∧
    (enterState s).readReg64 .x19 = s.readReg64 .x0 ∧ (enterState s).readReg64 .x20 = s.readReg64 .x1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  all_goals simp [enterState, State.writeReg64, State.readReg64, State.setPC,
    RegFile.read, RegFile.write, Reg.x19, Reg.x20]

theorem enter_path {base : Word} (s : State) (grants : SaveGrants s) (pc : s.pc = base)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, events.length = 10 ∧ LinkedExecution (imageAt base) s events (enterState s) := by
  have effect := enter_effect s grants
  have running : (runDecoded enterCode s).status = .Running := by rw [effect, enter_state.2.2.2.1, live]
  have pos : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, replay⟩ := fragment_replay fragment_starts.1 pos loaded running
  rw [effect] at replay
  exact ⟨events, replay.event_count.trans (by rfl),
    replay_linked (routine := Code.roots) replay (checkStraightLine_permitted fragment_starts.1)⟩

end Crypto.Kzg.RootsOfUnity.ARM64
