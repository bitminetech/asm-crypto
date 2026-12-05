import Proofs.KzgFrInverse.ARMLinked

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code saveCode frameMem)
open Crypto.Poly1305.ARM64 (run_append call_state)

def exponentBase (base : Word) : Word := base + BitVec.ofNat 64 arm64ExponentOffset

structure SaveGrants (s : State) : Prop where
  aligned : s.spAligned = true
  saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def saved (s : State) : State :=
  let saved := enteredState s 96
  (saved.writeReg64 .x2 (exponentBase s.pc)).setPC (s.pc + 32#64)

theorem save_effect (s : State) (can : SaveGrants s) : runDecoded inverseEnter s = saved s := by
  have prologue : runDecoded (saveCode 96#64) s = enteredState s 96#64 :=
    enter_code s _ can.aligned can.saveAligned can.writes
  rw [inverseEnter, run_append]
  change runDecoded _ (runDecoded (saveCode 96#64) s) = saved s
  rw [prologue]
  let t := enteredState s 96#64
  change (t.writeReg64 .x2 (t.pc + BitVec.ofNat 64 (arm64ExponentOffset - 0x1c))).advancePC = saved s
  have pc : t.pc = s.pc + 28#64 := rfl
  have literal : 28#64 + BitVec.ofNat 64 (arm64ExponentOffset - 0x1c) = BitVec.ofNat 64 arm64ExponentOffset := by
    decide +kernel
  have advanceWrite (a : Word) : ((t.writeReg64 .x2 a).advancePC) =
      (t.writeReg64 .x2 a).setPC (t.pc + 4#64) := rfl
  rw [advanceWrite, pc, BitVec.add_assoc, BitVec.add_assoc, literal]
  rfl

def enteredPower (s : State) : State :=
  ((saved s).writeReg64 .lr (s.pc + 36#64)).setPC (powerBase s.pc)

theorem enter_power_effect (s : State) : execute enterPower (saved s) = enteredPower s := by
  rw [enterPower, call_state]
  change ((saved s).writeReg64 .lr (s.pc + 32#64 + 4#64)).setPC
      (s.pc + 32#64 + BitVec.ofInt 64 (arm64PowerDelta - 0x20)) = _
  simp only [BitVec.add_assoc]
  have link : 32#64 + 4#64 = 36#64 := by decide +kernel
  have target : 32#64 + BitVec.ofInt 64 (arm64PowerDelta - 0x20) = BitVec.ofInt 64 arm64PowerDelta := by
    decide +kernel
  rw [link, target]
  rfl

theorem power_entry_registers (s : State) :
    (enteredPower s).status = s.status ∧
      (enteredPower s).pc = powerBase s.pc ∧
      (enteredPower s).mem = frameMem s 96 ∧
      (enteredPower s).sp = s.sp - 96#64 ∧
      (enteredPower s).readReg64 .x0 = s.readReg64 .x0 ∧
      (enteredPower s).readReg64 .x1 = s.readReg64 .x1 ∧
      (enteredPower s).readReg64 .x2 = exponentBase s.pc ∧
      (enteredPower s).readReg64 .lr = s.pc + 36#64 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  all_goals simp [enteredPower, saved, enteredState, State.setPC, State.writeReg64, State.setMem,
    State.readReg64, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.lr, Reg.x29]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem inverse_entry_path {base : Word} (s : State) (can : SaveGrants s)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (imageAt base .inverse).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (enteredPower s) := by
  have effect := save_effect s can
  have savedLive : (saved s).status = .Running := live
  have startPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨before, beforeCall⟩ := fragment_replay inverse_entry_fetched startPC loaded
    ((congrArg State.status effect).trans savedLive)
  rw [effect] at beforeCall
  have allowed := checkStraightLine_permitted inverse_entry_fetched
  have savedCode := beforeCall.keeps_code allowed loaded
  have relative : ((saved s).pc - base).toNat = 0x20 := by
    change (s.pc + 32#64 - base).toNat = _
    rw [pc, address_delta]
    rfl
  have site := declared_instruction arm64InverseInstructions base (saved s).pc 0x20 enterPower relative inverse_call_fetched
  have fetched := loaded_fetch_of_fetch (prog := imageAt base .inverse) savedCode site
  have went : execute enterPower (saved s) = enteredPower s := enter_power_effect s
  have running : (execute enterPower (saved s)).status = .Running :=
    (congrArg State.status went).trans (power_entry_registers s).1 |>.trans live
  have branch : LinkedExecution (imageAt base) (saved s) [instructionObservation enterPower (saved s)]
      (execute enterPower (saved s)) :=
    LinkedExecution.step (imageAt := imageAt base) (routine := Image.inverse)
      (.call _) savedLive site fetched (.nil _ running)
  rw [went] at branch
  exact ⟨_, (replay_linked (imageAt := imageAt base) (routine := Image.inverse) beforeCall allowed).append branch⟩

end Crypto.Kzg.FrInverse.ARM64
