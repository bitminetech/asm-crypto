import Proofs.BlsG2Double.ARMCode
import Proofs.BlsG2Double.MemoryPlan
import Proofs.Poly1305.ARM64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Double.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm subImm callerEnter enter_caller reserveLocals run_append call_state)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.ChaCha20.ARM64 (execute)

def layout (initial : Arm64.State) : Layout :=
  ⟨initial.readReg64 .x0, initial.readReg64 .x1, initial.sp - 512#64, ⟨initial.sp - 896#64, 384⟩⟩

structure Pointers (l : Layout) (state : Arm64.State) : Prop where
  src : state.readReg64 .x20 = l.source
  dst : state.readReg64 .x19 = l.destination
  work : state.sp = l.work

def savedMemory (s : Arm64.State) : Arm64.Memory :=
  let address := s.sp - 32#64
  s.mem.write64 address (s.readReg64 .x29)
    |>.write64 (address + 8#64) (s.readReg64 .lr)
    |>.write64 (address + 16#64) (s.readReg64 .x19)
    |>.write64 (address + 24#64) (s.readReg64 .x20)

structure Captured (initial state : Arm64.State) : Prop where
  pointers : Pointers (layout initial) state
  memory : state.mem = savedMemory initial
  pc : state.pc = initial.pc + 24#64
  live : state.status = initial.status

def captured (initial : Arm64.State) := runDecoded capture initial

theorem capture_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 32#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.sp - 32#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true) :
    Captured s (captured s) := by
  have currentAlign : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
  have savedAlign : s.sp + 18446744073709551584#64 &&& 15#64 = 0#64 := by
    simpa only [BitVec.sub_eq_add_neg, show -32#64 = 18446744073709551584#64 from rfl] using frameAligned
  have w0 : s.mem.canWrite (s.sp + 18446744073709551584#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp + 18446744073709551592#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp + 18446744073709551608#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨3, by decide⟩
  have allocate :
      (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551135#64 true).1 =
        s.sp + 18446744073709551104#64 := by
    have delta : (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551135#64 true).1 =
        s.sp + 18446744073709551584#64 - 480#64 :=
      addWithCarry64_sub _ 480#64
    rw [delta]
    bv_omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := { decide := true, maxDischargeDepth := 64 }) [captured, capture, layout, runDecoded,
      execInstWithSvc, execStp, execAddSubImm, evalAddSub, execLogicalShift, evalLogical, shiftVal,
      shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, RegFile.read, RegFile.write, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, Memory.writeSized, savedMemory, State.spAligned, currentAlign, savedAlign, canWrite_write64,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, addWithCarry64_add, allocate,
      Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x29, Reg.lr, addImm, subImm, move, w0, w1, w2, w3]

def stateArgs (stage : Stage) (s : Arm64.State) : Arm64.State := runDecoded (arguments stage) s

def entered (stage : Stage) (offset : Nat) (s : Arm64.State) : Arm64.State :=
  execute (call stage offset) (stateArgs stage s)

structure Prepared (l : Layout) (stage : Stage) (s t : Arm64.State) : Prop where
  pointers : Pointers l t
  output : t.readReg64 (if callee stage = .square then .x1 else .x2) = (workSlot l stage.output).base
  left : t.readReg64 .x0 = (operandRegion l stage.left).base
  right : callee stage ≠ .square → t.readReg64 .x1 = (operandRegion l stage.right).base
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (arguments stage).length)
  live : t.status = s.status

private theorem expand_offset (i : Nat) (limit : i < 10) :
    (BitVec.ofNat 12 (96 * i)).zeroExtend 64 = BitVec.ofNat 64 ((96 : Nat) * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have small : 96 * i < 2^12 := by omega
  rw [Nat.mod_eq_of_lt small]

theorem argument_effect (l : Layout) (stage : Stage) (s : Arm64.State) (p : Pointers l s) :
    Prepared l stage s (stateArgs stage s) := by
  rcases stage with ⟨op, o, left, right⟩
  rcases p with ⟨src, dst, work⟩
  change s.regs.regs 20#5 = l.source at src
  change s.regs.regs 19#5 = l.destination at dst
  by_cases unary : callee ⟨op, o, left, right⟩ = .square
  <;> cases left <;> cases right <;>
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) (disch := omega) [stateArgs, arguments, address, addImm, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
      operandRegion, inputSlot, workSlot, workRegion, pointRegion, BlsFp12Conjugate.slice,
      src, dst, work, expand_offset, unary]

theorem entered_effect (l : Layout) (stage : Stage) (s : Arm64.State) (p : Pointers l s)
    (base : Word) (offset : Nat) (offsetEnough : 4 * (arguments stage).length ≤ offset)
    (pc : s.pc = base + BitVec.ofNat 64 (offset - 4 * (arguments stage).length)) :
    let t := entered stage offset s
    Pointers l t ∧ t.readReg64 (if callee stage = .square then .x1 else .x2) = (workSlot l stage.output).base ∧
    t.readReg64 .x0 = (operandRegion l stage.left).base ∧
    (callee stage ≠ .square → t.readReg64 .x1 = (operandRegion l stage.right).base) ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = base + BitVec.ofInt 64 (Callee.delta (callee stage)) ∧
    t.readReg64 .lr = base + BitVec.ofNat 64 (offset + 4) := by
  have args := argument_effect l stage s p
  have position : (stateArgs stage s).pc = base + BitVec.ofNat 64 offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have displacement : BitVec.ofNat 64 offset +
      BitVec.ofInt 64 (Callee.delta (callee stage) - offset) = BitVec.ofInt 64 (Callee.delta (callee stage)) := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  dsimp only [entered, call]
  rw [call_state]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, args.memory, args.live, ?_, ?_⟩
  · exact args.pointers.src
  · exact args.pointers.dst
  · exact args.pointers.work
  · have output := args.output
    by_cases unary : callee stage = .square
    · rw [if_pos unary] at output ⊢
      exact output
    · rw [if_neg unary] at output ⊢
      exact output
  · exact args.left
  · exact args.right
  · change (stateArgs stage s).pc + _ = _
    rw [position, BitVec.add_assoc, displacement]
  · change ((stateArgs stage s).writeReg64 .lr ((stateArgs stage s).pc + 4#64)).readReg64 .lr = _
    simp (config := {decide := true}) [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr, position, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsG2Double.ARM64
