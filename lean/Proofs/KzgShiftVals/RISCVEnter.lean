import Proofs.KzgShiftVals.RISCVInvocation
import Proofs.KzgShiftVals.RISCVFrame

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (frameBase frameMemory framed frame_enter)


def copiedArgs (s : CPU) : CPU :=
  (((s.put 9#5 (s.reg 10#5)).put 18#5 (s.mem.read64 (s.reg 11#5))).put 19#5 (s.reg 12#5)).advance 8

def entered (s : CPU) : CPU := copiedArgs (framed s)

private theorem argument_moves (s : CPU) :
    execute [move 9 10, scalar (.load .double 18 11 0) 4, move 19 12] s = copiedArgs s := by
  simp (config := {decide := true}) [copiedArgs, execute, move, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, reg_advance, reg_put]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc, show s.reg 0#5 = 0#64 from reg_zero s]

theorem enter_effect (s : CPU) : execute enter s = entered s := by
  rw [enter, execute_append, frame_enter, argument_moves]
  rfl

structure Entered (s out : CPU) : Prop where
  pc : out.pc = s.pc + 36#64
  stack : out.reg 2#5 = (localPower s).base
  values : out.reg 9#5 = s.reg 10#5
  count : out.reg 18#5 = (frameMemory s).read64 (s.reg 11#5)
  factor : out.reg 19#5 = s.reg 12#5
  memory : out.mem = frameMemory s

private theorem framed_arg (s : CPU) (r : Reg) (outside : r ≠ 2#5) : (framed s).reg r = s.reg r := by
  change (s.put 2#5 (frameBase s)).reg r = _
  rw [reg_put, if_neg outside]
  split
  · rename_i zero
    subst r
    exact (reg_zero s).symm
  · rfl

theorem enter_fields (s : CPU) : Entered s (entered s) := by
  have framedStack : (framed s).reg 2#5 = (localPower s).base := by
    change (s.put 2#5 (frameBase s)).reg 2#5 = frameBase s
    simp (config := {decide := true})
  let t := framed s
  unfold entered copiedArgs
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · change s.pc + 28#64 + 8#64 = _
    rw [BitVec.add_assoc]
    rfl
  · change ((((t.put 9#5 _).put 18#5 _).put 19#5 _).advance 8).reg 2#5 = _
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_false] using framedStack
  · change ((((t.put 9#5 _).put 18#5 _).put 19#5 _).advance 8).reg 9#5 = _
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_false, if_true] using framed_arg s 10#5 (by decide)
  · change ((((t.put 9#5 _).put 18#5 _).put 19#5 _).advance 8).reg 18#5 = _
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_false, if_true] using congrArg (frameMemory s).read64 (framed_arg s 11#5 (by decide))
  · change ((((t.put 9#5 _).put 18#5 _).put 19#5 _).advance 8).reg 19#5 = _
    simpa (config := {decide := true}) only [reg_advance, reg_put, if_false, if_true] using framed_arg s 12#5 (by decide)

def located (s : CPU) : CPU := execute locateOne s

structure Located (s t : CPU) (source : Addr) : Prop where
  pc : t.pc = s.pc + 12#64
  source : t.reg 29#5 = source
  destination : t.reg 30#5 = s.reg 2#5
  count : t.reg 7#5 = 4#64
  memory : t.mem = s.mem

private theorem locate_effect (s : CPU) :
    located s =
      (((s.put 29#5 (s.pc + 16384#64 + (-1380#64))).put 30#5 (s.reg 2#5)).put 7#5 4#64).advance 12 := by
  simp (config := {decide := true}) [located, locateOne, execute, move, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    reg_advance, reg_put, pc_advance]
  simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc, reg_zero]

theorem locate_fields {base : Addr} {s : CPU} (site : s.pc = base + 36#64) :
    Located s (located s) (oneArea base).base := by
  rw [locate_effect]
  refine ⟨pc_advance _ _, ?_, by simp, by simp, rfl⟩
  simp only [reg_advance, reg_put]
  change s.pc + 16384#64 + (-1380#64) = _
  rw [site, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.Kzg.ShiftVals.RISCV64
