import Proofs.Ed25519FePow.ARM64LoopProduct
import Proofs.Ed25519PublicKey.ARM64PowerLatchTrace

namespace Crypto.Ed25519.FePow.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded addWithCarry64_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64
  (LinkedPath field_result field_outside latch_frame powerLatch_observes)
open Crypto.X25519.Mul.ARM64 (scratch)

private theorem latch_status_counter (s : Arm64.State) :
    (runDecoded powerLatch s).status = s.status ∧
      (runDecoded powerLatch s).readReg64 .x20 = s.readReg64 .x20 - 1#64 := by
  let updated := ((s.writeReg64 .x20 (s.readReg64 .x20 - 1#64)).setPState
    (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC
  have subtract : execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s = updated := by
    change ((s.writeReg64 .x20 (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).1).setPState
      (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have shape : runDecoded powerLatch s = execute (.bCond .GE (-52#64))
      (execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s) := rfl
  rw [shape, subtract]
  change (if Arm64.ConditionHolds .GE updated.pstate then updated.setPC (updated.pc + (-52#64)) else updated.advancePC).status = s.status ∧
    (if Arm64.ConditionHolds .GE updated.pstate then updated.setPC (updated.pc + (-52#64)) else updated.advancePC).readReg64 .x20 =
      s.readReg64 .x20 - 1#64
  split <;> exact ⟨rfl, rfl⟩

private theorem latch_pc (s : Arm64.State) (i : Fin 255) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    (runDecoded powerLatch s).pc = if 0 < i.val then s.pc - 48#64 else s.pc + 8#64 := by
  have events := powerLatch_observes s i counter
  have after := congrArg (fun xs : List InstructionObservation => xs[1]?.map InstructionObservation.nextPC) events
  have same : powerLatch = Crypto.Ed25519.PublicKey.ARM64.powerLatch := rfl
  rw [same]
  exact Option.some.inj after

structure SelectedRun (base : Word) (s : Arm64.State) : Prop where
  product : (powerChosen (squared s)).pc = base + 104#64 → PowerProductPlacement base s
  pc : (selected base s).pc = base + 120#64
  live : (selected base s).status = .Running
  stack : (selected base s).sp = s.sp
  keeps : ∀ i : Fin 3, let r := BitVec.ofNat 5 (19 + i.val)
    (selected base s).readReg64 (.gpr r) = s.readReg64 (.gpr r)
  path : LinkedPath s (selected base s)

set_option maxRecDepth 8192 in
theorem run_selected {base s i e} (start : LoopStart base s) (probe : ProbeRun base s i e) :
    SelectedRun base s := by
  have keeps (i : Fin 3) := (probe_keeps_saved (squared s) i).trans (probe.square.keeps i)
  have side (taken : (powerChosen (squared s)).pc = base + 104#64) := run_product start probe taken
  cases bit : e.testBit i.val
  · have pc : (powerChosen (squared s)).pc = base + 120#64 := by simpa [bit] using probe.branch
    have skip : (powerChosen (squared s)).pc ≠ base + 104#64 := by
      rw [pc]
      intro clash
      exact (by decide : (120#64 : Word) ≠ 104#64) ((BitVec.add_right_inj base).mp clash)
    have shape : selected base s = powerChosen (squared s) := by simp [selected, skip]
    refine ⟨fun taken => (skip taken).elim, ?_, ?_, ?_, ?_, ?_⟩
    · rw [shape, pc]
    · rw [shape]; exact probe.live
    · rw [shape]; exact probe.stack
    · intro i; rw [shape]; exact keeps i
    · rw [shape]; exact probe.path
  · have pc : (powerChosen (squared s)).pc = base + 104#64 := by simpa [bit] using probe.branch
    have ran := side pc
    have shape : selected base s = multiplied s := by simp [selected, pc]
    refine ⟨fun h => (side h).placement, ?_, ?_, ?_, ?_, ?_⟩
    · rw [shape]; exact ran.pc
    · rw [shape]; exact ran.live
    · rw [shape]; exact ran.stack.trans probe.stack
    · intro i; rw [shape]; exact (ran.keeps i).trans (keeps i)
    · rw [shape]; exact ran.path

structure RoundRun (base : Word) (s : Arm64.State) (i : Fin 255) (e : Nat) : Prop where
  placement : PowerRoundPlacement base s i e
  pc : (powerRound base s).pc = base + (if i.val = 0 then 128#64 else 72#64)
  stack : (powerRound base s).sp = s.sp
  counter : (powerRound base s).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64
  destination : (powerRound base s).readReg64 .x19 = s.readReg64 .x19
  exponent : (powerRound base s).readReg64 .x21 = s.readReg64 .x21
  path : LinkedPath s (powerRound base s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem run_round {base address : Word} {s : Arm64.State} {i : Fin 255} {e : Nat}
    (start : LoopStart base s) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (pointer : s.readReg64 .x21 = address) (table : ExponentTable address e s)
    (apart : TableApart address s.sp) :
    RoundRun base s i e := by
  have probe := run_probe start counter pointer table apart
  have pick := run_selected start probe
  have square := probe.square
  obtain ⟨_, sqTrace⟩ := square.path
  obtain ⟨pickEvents, pickTrace⟩ := pick.path
  have live := (latch_status_counter (selected base s)).1.trans pick.live
  have pickedIndex := (pick.keeps 1).trans counter
  have stepPC := latch_pc (selected base s) i pickedIndex
  have place : PowerRoundPlacement base s i e :=
    ⟨start.pc, start.wrapper, square.site, square.siteLive, square.access, square.text,
      square.result, sqTrace.keepsCode start.wrapper, square.live, probe.grants,
      pick.product, pick.pc, pickTrace.keepsCode start.wrapper, live⟩
  have suffix := PowerPath.fragment power_decodes.2.2.2.2.2.2.2.1 pick.pc place.latchText live
  have graph := (show LinkedPath s (selected base s) from ⟨pickEvents, pickTrace⟩).trans suffix.linked
  have finishStack := (latch_frame (selected base s)).2.trans pick.stack
  have keep := decoded_register_frame (fun r => r == 19 || r == 21) powerLatch (selected base s)
    (by decide +kernel)
  refine ⟨place, ?_, finishStack, (latch_status_counter (selected base s)).2.trans (congrArg (· - 1#64) pickedIndex),
    (keep.regs 19 (by decide)).trans (pick.keeps 0), (keep.regs 21 (by decide)).trans (pick.keeps 2), graph⟩
  change (runDecoded powerLatch (selected base s)).pc = _
  rw [stepPC, pick.pc]
  by_cases done : i.val = 0
  · simp [done, BitVec.add_assoc]
  · have more : 0 < i.val := by omega
    simp only [if_neg done, if_pos more, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem round_keeps_cell {base s i e p} (placement : PowerRoundPlacement base s i e)
    (acc : 32 ≤ (p - (s.sp + 32#64)).toNat) (work : 64 ≤ (p - (s.sp - 64#64)).toNat) :
    (powerRound base s).mem.cells p = s.mem.cells p := by
  let before := powerChosen (squared s)
  have squareCell := square_keeps_cell placement.square acc work
  have probeMem : before.mem = (squared s).mem := (power_chosen _ i e placement.probe).2
  have probeCell : before.mem.cells p = s.mem.cells p := by
    rw [probeMem]
    exact squareCell
  have beforeSP : before.sp = s.sp := (probe_keeps_stack _).trans
    ((field_result .mul _ placement.square).stack.trans
      (call_arguments s 32#12 (BitVec.ofNat 64 multiplierOffset - 84#64)).2.2.2.1)
  have pick : (selected base s).mem.cells p = s.mem.cells p := by
    unfold selected
    split
    · next taken =>
      have args : let t := productEntry s
          t.readReg64 .x0 = before.sp + 32#64 ∧ t.readReg64 .x1 = before.sp + 32#64 ∧
            t.readReg64 .x2 = before.sp ∧ t.sp = before.sp ∧ t.mem = before.mem := by
        unfold productEntry
        simpa using call_arguments before 0#12 (BitVec.ofNat 64 multiplierOffset - 116#64)
      have scratchAt : scratch (productEntry s) = s.sp - 64#64 := by
        unfold scratch
        rw [args.2.2.2.1, beforeSP]
        rfl
      have preserved := field_outside .mul (productEntry s) (placement.product taken).field p
        (by rw [args.1, beforeSP]; exact acc) (fun _ => by rw [scratchAt]; exact work)
      unfold multiplied
      exact preserved.trans ((congrArg (fun m : Arm64.Memory => m.cells p) args.2.2.2.2).trans probeCell)
    · exact probeCell
  have code : powerLatch = Crypto.Ed25519.PublicKey.ARM64.powerLatch := rfl
  unfold powerRound
  rw [code, (latch_frame (selected base s)).1]
  exact pick

end Crypto.Ed25519.FePow.ARM64
