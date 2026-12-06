import Proofs.AES128GCMAE.RISCVGuard
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution savedOffset savedBase reservedStack scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

private inductive FrameOperation where
  | adjust (delta : BitVec 64)
  | save (slot : FrameSlot)
  | restore (slot : FrameSlot)

private def frameOp (locals width : Nat) : FrameOperation → Crypto.Poly1305.RISCV64.Op
  | .adjust delta => scalar (.addi 2#5 2#5 delta) width
  | .save slot => scalar (.store .double slot.register 2#5 (savedOffset locals slot)) width
  | .restore slot => scalar (.load .double slot.register 2#5 (savedOffset locals slot)) width

private def enterFrame (locals : Nat) : List FrameOperation :=
  .adjust (-BitVec.ofNat 64 (locals + 112)) :: frameSlots.map .save

private def leaveFrame (locals : Nat) : List FrameOperation :=
  frameSlots.map .restore ++ [.adjust (BitVec.ofNat 64 (locals + 112))]

def wrapperEnterCode : List Crypto.Poly1305.RISCV64.Op := (enterFrame 816).map (frameOp 816 4)
def wrapperLeaveCode : List Crypto.Poly1305.RISCV64.Op := (leaveFrame 816).map (frameOp 816 4) ++ [scalar .ret 2]

def wrapperStack (s : CPU) : BitVec 64 := reservedStack s 816
def wrapperSavedMemory (s : CPU) : Crypto.RISCV64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

set_option maxRecDepth 8192 in
theorem wrapper_frame_code_bound :
    (instructions.take 14).mapM decodeChunk = some (wrapperEnterCode.map Op.core) ∧
    (instructions.drop (instructions.length - 15)).mapM decodeChunk = some (wrapperLeaveCode.map Op.core) := by
  decide +kernel

private def shifted (s : CPU) (delta : BitVec 64) : CPU := {s with pc := s.pc + delta}

private theorem frame_step_width (locals : Nat) (op : FrameOperation) (s : CPU) (delta : BitVec 64) :
    (frameOp locals 4 op).step (shifted s delta) = shifted ((frameOp locals 2 op).step s) (delta + 2#64) := by
  cases op <;>
    simp [frameOp, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance,
      Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, shifted, BitVec.add_assoc] <;>
    rw [← BitVec.add_assoc, BitVec.add_comm 2#64 delta, BitVec.add_assoc] <;> rfl

private theorem frame_code_width (locals : Nat) (code : List FrameOperation) (s : CPU) (delta : BitVec 64) :
    Crypto.Poly1305.RISCV64.execute (code.map (frameOp locals 4)) (shifted s delta) =
      shifted (Crypto.Poly1305.RISCV64.execute (code.map (frameOp locals 2)) s)
        (delta + BitVec.ofNat 64 (2 * code.length)) := by
  induction code generalizing s delta with
  | nil =>
    change shifted s delta = shifted s (delta + 0#64)
    rw [BitVec.add_zero]
  | cons op tail ih =>
    change Crypto.Poly1305.RISCV64.execute (tail.map (frameOp locals 4)) ((frameOp locals 4 op).step (shifted s delta)) =
      shifted (Crypto.Poly1305.RISCV64.execute (tail.map (frameOp locals 2)) ((frameOp locals 2 op).step s)) _
    rw [frame_step_width, ih]
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm 2#64]

private theorem shifted_zero (s : CPU) : shifted s 0#64 = s := by simp [shifted]

private theorem shifted_eq (s : CPU) (delta : BitVec 64) : shifted s delta = {s with pc := s.pc + delta} := rfl

private theorem execute_ret (s : CPU) : Crypto.Poly1305.RISCV64.execute [scalar .ret 2] s = (scalar .ret 2).step s := rfl

private theorem frame_code_width_from_entry (locals : Nat) (code : List FrameOperation) (s : CPU) :
    Crypto.Poly1305.RISCV64.execute (code.map (frameOp locals 4)) s =
      shifted (Crypto.Poly1305.RISCV64.execute (code.map (frameOp locals 2)) s) (BitVec.ofNat 64 (2 * code.length)) := by
  simpa only [shifted_zero, BitVec.zero_add] using frame_code_width locals code s 0#64

private theorem narrow_enter (locals : Nat) : (enterFrame locals).map (frameOp locals 2) = callerEnter locals := by
  simp [enterFrame, frameOp, callerEnter, List.map_map, Function.comp_def]

private theorem narrow_leave (locals : Nat) : (leaveFrame locals).map (frameOp locals 2) ++ [scalar .ret 2] =
    callerLeave locals := by
  simp [leaveFrame, frameOp, callerLeave, List.map_append, List.map_map, Function.comp_def]

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute shifted

set_option maxRecDepth 8192 in
theorem wrapper_enter_effect (s : CPU) :
    let out := Crypto.Poly1305.RISCV64.execute wrapperEnterCode s
    out.regs = (s.put 2#5 (wrapperStack s)).regs ∧ out.mem = wrapperSavedMemory s ∧ out.pc = s.pc + 56#64 := by
  have shiftedEffect := frame_code_width_from_entry 816 (enterFrame 816) s
  rw [narrow_enter] at shiftedEffect
  obtain ⟨regs, pc, memory⟩ := caller_enter_execution s 816
  dsimp only [wrapperEnterCode]
  rw [shiftedEffect]
  rw [shifted_eq]
  refine ⟨regs, memory, ?_⟩
  change (Crypto.Poly1305.RISCV64.execute (callerEnter 816) s).pc + 28#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

private theorem ret_shifted (s : CPU) (delta : BitVec 64) : (scalar .ret 2).step (shifted s delta) = (scalar .ret 2).step s := by
  rw [shifted_eq]
  rfl

set_option maxRecDepth 8192 in
theorem wrapper_leave_effect (s : CPU) :
    Crypto.Poly1305.RISCV64.execute wrapperLeaveCode s = Crypto.Poly1305.RISCV64.execute (callerLeave 816) s := by
  rw [wrapperLeaveCode, Crypto.Poly1305.RISCV64.execute_append, frame_code_width_from_entry]
  rw [← narrow_leave 816, Crypto.Poly1305.RISCV64.execute_append]
  rw [execute_ret, execute_ret, ret_shifted]

end Crypto.AES128GCMAE.RISCV64
