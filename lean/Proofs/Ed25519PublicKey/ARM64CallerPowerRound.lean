import Proofs.Ed25519PublicKey.ARM64CallerPowerProduct

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Baseline (BorrowScope)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)
open Crypto.X25519.Invert (exponent)

private theorem powerLatchStatusCounter (s : Arm64.State) :
    (runDecoded powerLatch s).status = s.status ∧
      (runDecoded powerLatch s).readReg64 .x20 = s.readReg64 .x20 - 1#64 := by
  let updated := ((s.writeReg64 .x20 (s.readReg64 .x20 - 1#64)).setPState
    (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC
  have subtract : execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s = updated := by
    change ((s.writeReg64 .x20 (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC = _
    rw [Crypto.ARM64.Imported.addWithCarry64_sub]
  have shape : runDecoded powerLatch s = execute (.bCond .GE (-52#64))
      (execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s) := rfl
  rw [shape, subtract]
  change (if Arm64.ConditionHolds .GE updated.pstate then updated.setPC (updated.pc + (-52#64)) else updated.advancePC).status = s.status ∧
    (if Arm64.ConditionHolds .GE updated.pstate then updated.setPC (updated.pc + (-52#64)) else updated.advancePC).readReg64 .x20 =
      s.readReg64 .x20 - 1#64
  split <;> exact ⟨rfl, rfl⟩

private theorem powerLatchCursor (s : Arm64.State) (i : Fin 255) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    (runDecoded powerLatch s).pc = (if 0 < i.val then s.pc - 48#64 else s.pc + 8#64) := by
  have obs := powerLatch_observes s i index
  have after := congrArg (fun xs : List InstructionObservation => xs[1]?.map InstructionObservation.nextPC) obs
  exact Option.some.inj after

structure PowerCallerSelected (base : Word) (s : Arm64.State) : Prop where
  product : (powerChosen (squared s)).pc = base + 104#64 → PowerProductPlacement base s
  latch : (powerRoundSelected base s).pc = base + 120#64
  live : (powerRoundSelected base s).status = .Running
  path : LinkedPath s (powerRoundSelected base s)

private theorem powerSelectSkip {base : Word} {s : Arm64.State} (pc : (powerChosen (squared s)).pc = base + 120#64) :
    (powerChosen (squared s)).pc ≠ base + 104#64 := by
  rw [pc]
  intro clash
  have impossible : 120#64 = 104#64 := (BitVec.add_right_inj base).mp clash
  exact (by decide : (120#64 : Word) ≠ 104#64) impossible

set_option maxRecDepth 8192 in
theorem callerPower_select {root base table s i} (call : PowerLoopCaller root base table s)
    (probe : PowerCallerProbe root base table s i) : PowerCallerSelected base s := by
  have product (taken : (powerChosen (squared s)).pc = base + 104#64) :=
    callerPower_product call probe taken
  cases hit : exponent.testBit i.val
  · have pc : (powerChosen (squared s)).pc = base + 120#64 := by simpa only [hit, Bool.false_eq_true, if_false] using probe.branch
    have skip := powerSelectSkip pc
    have shape : powerRoundSelected base s = powerChosen (squared s) := by unfold powerRoundSelected; rw [if_neg skip]
    exact ⟨fun taken => (skip taken).elim, congrArg Arm64.State.pc shape |>.trans pc,
      congrArg Arm64.State.status shape |>.trans probe.live, shape.symm ▸ probe.path⟩
  · have pc : (powerChosen (squared s)).pc = base + 104#64 := by simpa only [hit, if_true] using probe.branch
    have ran := product pc
    have shape : powerRoundSelected base s = multiplied s := by unfold powerRoundSelected; rw [if_pos pc]
    exact ⟨fun h => (product h).place, congrArg Arm64.State.pc shape |>.trans ran.returned,
      congrArg Arm64.State.status shape |>.trans ran.live, shape.symm ▸ ran.path⟩

structure PowerCallerStep (root base table : Word) (s : Arm64.State) (i : Fin 255) : Prop where
  placement : PowerRoundPlacement base s i
  pc : (powerRound base s).pc = base + (if i.val = 0 then 128#64 else 72#64)
  stack : (powerRound base s).sp = root - 640#64
  exponentPtr : (powerRound base s).readReg64 .x21 = table
  counter : (powerRound base s).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64
  path : LinkedPath s (powerRound base s)

set_option maxRecDepth 8192 in
theorem callerPower_round {root base table s} {scope : BorrowScope} (call : PowerLoopCaller root base table s)
    (permissions : ScopedPermissions scope s.mem) (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val))
    (i : Fin 255) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val) : PowerCallerStep root base table s i := by
  have probe := callerPower_probe call permissions outside i index
  have square := probe.square
  have selected := callerPower_select call probe
  have text := call.text.transport selected.path
  have cursor := powerLatchStatusCounter (powerRoundSelected base s)
  have live : (powerRound base s).status = .Running := cursor.1.trans selected.live
  have place : PowerRoundPlacement base s i :=
    ⟨call.pc, call.text.code, square.site, square.siteLive, square.access, square.calleeText,
      square.squaredPC, (call.text.transport square.path).code, square.squaredLive, probe.access,
      selected.product, selected.latch, text.code, live⟩
  have count := powerSelected_counter place
  have nextPC : (powerRound base s).pc = base + (if i.val = 0 then 128#64 else 72#64) := by
    rw [show (powerRound base s).pc = _ from powerLatchCursor _ i count, selected.latch]
    by_cases zero : i.val = 0
    · rw [zero, if_pos rfl, if_neg (by decide : ¬0 < 0), BitVec.add_assoc]
      rfl
    · rw [if_neg zero, if_pos (by omega : 0 < i.val), BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
  exact ⟨place, nextPC, (powerRound_stack place).trans call.stack, (round_keepsExponent place).trans call.exponentPtr,
    cursor.2.trans (congrArg (· - 1#64) count), (powerRound_replays base s i place).linked⟩

end Crypto.Ed25519.PublicKey.ARM64
