import Proofs.BlsG1Add.ARMStandardCode
import Proofs.BlsG1Add.ARMEntry
import Proofs.BlsG1Add.StandardMemory

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Add.Standard.ARM64

open Crypto.BlsG1Add
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Add.ARM64 (Pointers address)

def stateArgs (stage : Stage) (s : Arm64.State) : Arm64.State := runDecoded (arguments stage) s

structure Prepared (l : Layout) (stage : Stage) (s t : Arm64.State) : Prop where
  pointers : Pointers l t
  output : t.readReg64 .x2 = (workSlot l stage.output).base
  left : t.readReg64 .x0 = (stage.left.region l).base
  right : t.readReg64 .x1 = (stage.right.region l).base
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status

private theorem expand_offset (i : Nat) (limit : i < 15) :
    (BitVec.ofNat 12 (48*i)).zeroExtend 64 = BitVec.ofNat 64 (48*i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have small : 48*i < 2^12 := by omega
  rw [Nat.mod_eq_of_lt small]

theorem argument_effect (l : Layout) (stage : Stage) (s : Arm64.State) (p : Pointers l s) :
    Prepared l stage s (stateArgs stage s) := by
  rcases stage with ⟨op, o, left, right⟩
  rcases p with ⟨fp, sp, dst, work⟩
  change s.regs.regs 19#5 = l.first at fp
  change s.regs.regs 20#5 = l.second at sp
  change s.regs.regs 21#5 = l.destination at dst
  cases left <;> cases right <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) (disch := omega) [stateArgs, arguments, address, addImm, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc,
      Operand.region, inputSlot, workSlot, workRegion, BlsG1Double.pointRegion, BlsFp12Conjugate.slice,
      source, fp, sp, dst, work, expand_offset]


def entered (stage : Stage) (offset : Nat) (s : Arm64.State) : Arm64.State :=
  execute (call (delta stage.operation) offset) (stateArgs stage s)

theorem entered_effect (l : Layout) (stage : Stage) (s : Arm64.State) (p : Pointers l s)
    (base : Word) (offset : Nat) (offsetEnough : 12 ≤ offset)
    (pc : s.pc = base + BitVec.ofNat 64 (offset - 12)) :
    let t := entered stage offset s
    Pointers l t ∧ t.readReg64 .x2 = (workSlot l stage.output).base ∧
    t.readReg64 .x0 = (stage.left.region l).base ∧ t.readReg64 .x1 = (stage.right.region l).base ∧
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = base + BitVec.ofInt 64 (delta stage.operation) ∧
    t.readReg64 .lr = base + BitVec.ofNat 64 (offset + 4) := by
  have args := argument_effect l stage s p
  have position : (stateArgs stage s).pc = base + BitVec.ofNat 64 offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have displacement : BitVec.ofNat 64 offset +
      BitVec.ofInt 64 (delta stage.operation - offset) = BitVec.ofInt 64 (delta stage.operation) := by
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


end Crypto.BlsG1Add.Standard.ARM64
