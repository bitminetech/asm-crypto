import Proofs.BlsG2Add.ARMCode
import Proofs.BlsG2Add.MemoryPlan
import Proofs.Poly1305.ARM64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Add.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm callerEnter enter_caller reserveLocals run_append call_state)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)
open Crypto.ChaCha20.ARM64 (execute)

def layout (initial : Arm64.State) : Layout :=
  ⟨initial.readReg64 .x0, initial.readReg64 .x1, initial.readReg64 .x2, initial.sp - 1152#64, ⟨initial.sp - 1536#64, 384⟩⟩

structure Pointers (l : Layout) (state : Arm64.State) : Prop where
  first : state.readReg64 .x19 = l.first
  second : state.readReg64 .x20 = l.second
  dst : state.readReg64 .x21 = l.destination
  work : state.sp = l.work

structure Captured (initial state : Arm64.State) : Prop where
  pointers : Pointers (layout initial) state
  memory : state.mem = frameMem initial 96#64
  pc : state.pc = initial.pc + 44#64
  live : state.status = initial.status

def captured (initial : Arm64.State) := runDecoded capture initial

theorem capture_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    Captured s (captured s) := by
  unfold captured
  change Captured s (runDecoded (callerEnter 1056 ++ [move .x19 .x0, move .x20 .x1, move .x21 .x2]) s)
  rw [run_append, enter_caller _ _ aligned frameAligned writable]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [layout, reserveLocals, enteredState, runDecoded, move,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, BitVec.sub_sub]

def stateArgs (stage : Stage) (s : Arm64.State) : Arm64.State := runDecoded (arguments stage) s

def entered (stage : Stage) (offset : Nat) (s : Arm64.State) : Arm64.State :=
  execute (call stage offset) (stateArgs stage s)

structure Prepared (l : Layout) (stage : Stage) (s t : Arm64.State) : Prop where
  pointers : Pointers l t
  output : (if stage.callee = .square then t.readReg64 .x1 else t.readReg64 .x2) = (workSlot l stage.output).base
  left : t.readReg64 .x0 = (operandRegion l stage.left).base
  right : stage.callee ≠ .square → t.readReg64 .x1 = (operandRegion l stage.right).base
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (arguments stage).length)
  live : t.status = s.status

private theorem expand_offset (i : Nat) (limit : i < 11) :
    (BitVec.ofNat 12 (96 * i)).zeroExtend 64 = BitVec.ofNat 64 (96 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have small : 96 * i < 2^12 := by omega
  rw [Nat.mod_eq_of_lt small]

theorem argument_effect (l : Layout) (stage : Stage) (s : Arm64.State) (p : Pointers l s) :
    Prepared l stage s (stateArgs stage s) := by
  rcases stage with ⟨op, o, left, right⟩
  rcases p with ⟨first, second, dst, work⟩
  change s.regs.regs 19#5 = l.first at first
  change s.regs.regs 20#5 = l.second at second
  change s.regs.regs 21#5 = l.destination at dst
  by_cases unary : (Stage.mk op o left right).callee = .square
  <;> cases left <;> cases right <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) (disch := omega) [stateArgs, arguments, address, addImm, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
      operandRegion, inputSlot, workSlot, workRegion, pointRegion, BlsFp12Conjugate.slice,
      source, first, second, dst, work, expand_offset, unary]

theorem entered_effect (l : Layout) (stage : Stage) (s : Arm64.State) (p : Pointers l s)
    (base : Word) (offset : Nat) (offsetEnough : 4 * (arguments stage).length ≤ offset)
    (pc : s.pc = base + BitVec.ofNat 64 (offset - 4 * (arguments stage).length)) :
    let t := entered stage offset s
    Pointers l t ∧ (if stage.callee = .square then t.readReg64 .x1 else t.readReg64 .x2) = (workSlot l stage.output).base ∧
    t.readReg64 .x0 = (operandRegion l stage.left).base ∧
    (stage.callee ≠ .square → t.readReg64 .x1 = (operandRegion l stage.right).base) ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = base + BitVec.ofInt 64 (delta stage.callee) ∧
    t.readReg64 .lr = base + BitVec.ofNat 64 (offset + 4) := by
  have args := argument_effect l stage s p
  have position : (stateArgs stage s).pc = base + BitVec.ofNat 64 offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have displacement : BitVec.ofNat 64 offset +
      BitVec.ofInt 64 (delta stage.callee - offset) = BitVec.ofInt 64 (delta stage.callee) := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  dsimp only [entered, call]
  rw [call_state]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, args.memory, args.live, ?_, ?_⟩
  · exact args.pointers.first
  · exact args.pointers.second
  · exact args.pointers.dst
  · exact args.pointers.work
  · exact args.output
  · exact args.left
  · exact args.right
  · change (stateArgs stage s).pc + _ = _
    rw [position, BitVec.add_assoc, displacement]
  · change ((stateArgs stage s).writeReg64 .lr ((stateArgs stage s).pc + 4#64)).readReg64 .lr = _
    simp (config := {decide := true}) [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr, position, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsG2Add.ARM64
