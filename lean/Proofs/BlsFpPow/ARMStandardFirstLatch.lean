import Proofs.BlsFpPow.ARMStandardTopCopy
import Proofs.BlsFpPow.ARMStandardRounds

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (decrement)
open Crypto.BlsFpPow.ARM64 (latch_registers index_decreases)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

def firstLatch : List Instr := [decrement, .bCond .LT 160#64]

private theorem first_condition : ∀ i : Fin 96,
    ConditionHolds .LT (AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2 =
      decide (i.val = 0) := by decide +kernel

theorem first_progress (s : State) (i : Fin 96)
    (cursor : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    let next := runDecoded firstLatch s
    next.pc = (if i.val = 0 then s.pc + 164#64 else s.pc + 8#64) ∧
      next.readReg64 .x21 = s.readReg64 .x21 - 1#64 ∧
      next.mem = s.mem ∧ next.status = s.status := by
  let step := execute decrement s
  have staged : step = ((s.writeReg64 .x21 (s.readReg64 .x21 - 1#64)).setPState
    (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC := by
    change ((s.writeReg64 .x21 (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  have select : ConditionHolds .LT step.pstate = decide (i.val = 0) := by
    rw [staged]
    change ConditionHolds .LT (AddWithCarry64 (s.readReg64 .x21) (~~~1#64) true).2 = _
    rw [cursor, first_condition]
  have sequence : runDecoded firstLatch s = execute (.bCond .LT 160#64) step := rfl
  have branch : execute (.bCond .LT 160#64) step =
      if i.val = 0 then step.setPC (step.pc + 160#64) else step.advancePC := by
    change (if ConditionHolds .LT step.pstate then step.setPC (step.pc + 160#64) else step.advancePC) = _
    rw [select]
    by_cases hi : i.val = 0 <;> simp [hi]
  dsimp only
  rw [sequence, branch, staged]
  by_cases hi : i.val = 0 <;>
    simp (config := {decide := true}) [hi, State.advancePC, State.setPC, State.readReg64, State.writeReg64,
      State.setPState, RegFile.read, RegFile.write, Reg.x21, BitVec.add_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem first_latched {base : Word} (c : Invocation base) {s : State} (a : Fp) (n : Nat) (i : Fin 96)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 272#64)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (destination : s.readReg64 .x19 = (outputArea c.cpu).base)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (acc : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (table : ∀ j : Fin 16, 0 < j.val →
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out a i.val n := by
  let out := runDecoded firstLatch s
  have effect := first_progress s i index
  have running : out.status = .Running := effect.2.2.2.trans live
  have bytes : Checked 272 firstLatch := by decide +kernel
  obtain ⟨events, _, path⟩ := wrapper_fragment bytes pc wrapper running
  have memory : out.mem = s.mem := effect.2.2.1
  have stack : out.sp = s.sp := latch_registers s .LT 160#64 .sp (by decide)
  have exp : out.readReg64 .x20 = s.readReg64 .x20 := latch_registers s .LT 160#64 .x20 (by decide)
  refine ⟨out, events, path, ⟨?_, running, ?_, ?_, (latch_registers s .LT 160#64 .x19 (by decide)).trans destination, exp.trans address, ?_, ?_⟩⟩
  · refine ⟨stack.trans work.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside; rw [memory]; exact work.sameOutsideStack p outside
    · intro p len read; rw [memory]; exact work.readable p len read
    · intro p len; rw [memory]; exact work.writable p len
    · intro p saved; rw [memory]; exact work.saved p saved
  · change out.pc = _
    rw [effect.1, pc]
    by_cases zero : i.val = 0 <;> simp only [zero, if_true, if_false, BitVec.add_assoc] <;> rfl
  · intro nz
    have decreased : out.readReg64 .x21 = s.readReg64 .x21 - 1#64 := effect.2.1
    rw [decreased, index]
    exact index_decreases i.val (Nat.pos_of_ne_zero nz)
  · rw [memory]; exact acc
  · intro j pos; rw [memory]; exact table j pos

end Crypto.BlsFpPow.ARM64.Standard
