import Proofs.BlsFp2Add.RISCVCode
import Proofs.BlsFpAdd.RISCVSerial

namespace Crypto.BlsFp2Add.RISCV64

open Crypto.RISCV64 (CPU Reg Memory)
open Crypto.X25519.Add (Word)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core run_append)
open Crypto.Poly1305.RISCV64 (Op callerEnter callerLeave caller_enter_execution reservedStack savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

def reservedMemory (s : CPU) : Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

def calleeAddr (s : CPU) : Word := s.pc + BitVec.ofInt 64 riscvReferenceDelta

def lowerSetup (s : CPU) : CPU := runDecoded enter s

def upperSetup (s : CPU) : CPU := runDecoded ((args true).map .core) s

def dispatch (upper : Bool) (s : CPU) : CPU := (callInstruction upper).step s

private theorem execute_args (ops : List Op) (s : CPU) :
    runDecoded (ops.map .core) s = Crypto.Poly1305.RISCV64.execute ops s := run_core ops s

structure Entered (s out : CPU) : Prop where
  mem : out.mem = reservedMemory s
  pc : out.pc = s.pc + 40#64
  sp : out.reg 2#5 = s.reg 2#5 - 112#64
  dst : out.reg 10#5 = s.reg 10#5
  left : out.reg 11#5 = s.reg 11#5
  right : out.reg 12#5 = s.reg 12#5
  dstSaved : out.reg 9#5 = s.reg 10#5
  leftSaved : out.reg 18#5 = s.reg 11#5
  rightSaved : out.reg 19#5 = s.reg 12#5

private theorem copy_pointers (s : CPU) :
    let out := Crypto.Poly1305.RISCV64.execute (keepPointers ++ args false) s
    out.mem = s.mem ∧ out.pc = s.pc + 12#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 ∧ out.reg 12#5 = s.reg 12#5 ∧
      out.reg 9#5 = s.reg 10#5 ∧ out.reg 18#5 = s.reg 11#5 ∧ out.reg 19#5 = s.reg 12#5 := by
  have zero : s.reg 0#5 = 0#64 := rfl
  simp (config := {decide := true}) [keepPointers, args, Crypto.Poly1305.RISCV64.execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, BitVec.add_assoc]

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem lower_setup (s : CPU) : Entered s (lowerSetup s) := by
  let frame := Crypto.Poly1305.RISCV64.execute (callerEnter 0) s
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 0
  have register (r : Reg) : frame.reg r = (s.put 2#5 (reservedStack s 0)).reg r := by
    unfold CPU.reg
    rw [regs]
  have sp : frame.reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [register]
    simp [Crypto.RISCV64.reg_put, reservedStack]
  have dst : frame.reg 10#5 = s.reg 10#5 := by rw [register]; simp [Crypto.RISCV64.reg_put]
  have left : frame.reg 11#5 = s.reg 11#5 := by rw [register]; simp [Crypto.RISCV64.reg_put]
  have right : frame.reg 12#5 = s.reg 12#5 := by rw [register]; simp [Crypto.RISCV64.reg_put]
  have append (x y : List Op) (cpu : CPU) :
      Crypto.Poly1305.RISCV64.execute (x ++ y) cpu =
        Crypto.Poly1305.RISCV64.execute y (Crypto.Poly1305.RISCV64.execute x cpu) := by
    simp only [Crypto.Poly1305.RISCV64.execute, List.foldl_append]
  have lower : lowerSetup s = Crypto.Poly1305.RISCV64.execute (keepPointers ++ args false) frame := by
    simp only [lowerSetup, enter, List.append_assoc, List.map_append, run_append, execute_args, append]
    rfl
  rw [lower]
  obtain ⟨sameMem, nextPC, sameSP, sameDst, sameLeft, sameRight, savedDst, savedLeft, savedRight⟩ := copy_pointers frame
  refine ⟨sameMem.trans mem, nextPC.trans ?_, sameSP.trans sp, sameDst.trans dst, sameLeft.trans left,
    sameRight.trans right, savedDst.trans dst, savedLeft.trans left, savedRight.trans right⟩
  rw [pc, BitVec.add_assoc]
  rfl

attribute [local semireducible] Crypto.Poly1305.RISCV64.execute

set_option maxRecDepth 8192 in
theorem upper_setup (s : CPU) :
    let out := upperSetup s
    out.mem = s.mem ∧ out.pc = s.pc + 12#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 10#5 = s.reg 9#5 + 48#64 ∧ out.reg 11#5 = s.reg 18#5 + 48#64 ∧
      out.reg 12#5 = s.reg 19#5 + 48#64 := by
  simp only [upperSetup, execute_args]
  simp (config := {decide := true}) [args, Crypto.Poly1305.RISCV64.execute,
    Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, BitVec.add_assoc]

theorem dispatch_link (upper : Bool) (s : CPU) :
    (dispatch upper s).reg 1#5 = s.pc + 4#64 := by
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  simp [Crypto.RISCV64.reg_put]

theorem dispatch_target (base : CPU) (upper : Bool) (s : CPU)
    (pc : s.pc = base.pc + BitVec.ofNat 64 (callOffset upper)) :
    (dispatch upper s).pc = calleeAddr base := by
  cases upper <;>
    simp [dispatch, callInstruction, calleeAddr, Crypto.AES128CTR.RISCV64.Op.step, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, callOffset, pc,
      riscvReferenceDelta, BitVec.add_assoc]

theorem dispatch_mem (upper : Bool) (s : CPU) : (dispatch upper s).mem = s.mem := rfl

theorem dispatch_reg (upper : Bool) (s : CPU) (r : Reg) (away : r ≠ 1#5) :
    (dispatch upper s).reg r = s.reg r := by
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [Crypto.RISCV64.reg_put, if_neg away]
  split
  · rename_i zero
    rw [zero, Crypto.RISCV64.reg_zero]
  · rfl

end Crypto.BlsFp2Add.RISCV64
