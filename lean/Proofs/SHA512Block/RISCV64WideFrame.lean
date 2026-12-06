import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.SHA512Block.RISCV64FirstRoundCode

/-! The large SHA-512 and Ed25519 frames use full-width spills. The existing
callee frame proofs apply to register and memory state because these operations
use their widths only to advance the PC. -/
namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk callerEnter callerLeave caller_enter_execution
  caller_leave_execution caller_return_stack caller_return_slot caller_return_pc frameSlotAddress
  reloadedFrame reloaded_memory savedOffset reservedStack savedBase execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlot FrameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords)

def wideFrameOp : Op → Op
  | .core (.core (.scalar ⟨.addi d x imm, _⟩)) => scalar (.addi d x imm) 4
  | .core (.core (.scalar ⟨.load w d x imm, _⟩)) => scalar (.load w d x imm) 4
  | .core (.core (.scalar ⟨.store w r x imm, _⟩)) => scalar (.store w r x imm) 4
  | op => op

def frameOp : Op → Bool
  | .core (.core (.scalar ⟨.addi .., _⟩))
  | .core (.core (.scalar ⟨.load .., _⟩))
  | .core (.core (.scalar ⟨.store .., _⟩))
  | .core (.core (.scalar ⟨.ret, _⟩)) => true
  | _ => false

def FrameDataEqual (s t : CPU) : Prop := s.regs = t.regs ∧ s.mem = t.mem

theorem FrameDataEqual.step {s t : CPU} (same : FrameDataEqual s t)
    (i : Op) (scope : frameOp i = true) : FrameDataEqual ((wideFrameOp i).step s) (i.step t) := by
  obtain ⟨regs, memory⟩ := same
  have reg (r : Reg) : s.reg r = t.reg r := by simp [CPU.reg, regs]
  cases i with
  | core chacha =>
    cases chacha with
    | core hmac =>
      cases hmac with
      | scalar i =>
        obtain ⟨op, width⟩ := i
        cases op <;> simp only [frameOp, Bool.false_eq_true] at scope
        all_goals
          simp only [wideFrameOp, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, FrameDataEqual, CPU.put,
            CPU.advance, CPU.write, regs, memory, reg, and_self]
      | sub | lui | jal => cases scope
    | addImmediateWord => cases scope
  | mul | sltu => cases scope

theorem FrameDataEqual.run {s t : CPU} (same : FrameDataEqual s t)
    (ops : List Op) (scope : ops.all frameOp = true) :
    FrameDataEqual (execute (ops.map wideFrameOp) s) (execute ops t) := by
  induction ops generalizing s t with
  | nil => exact same
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at scope
    exact ih (same.step op scope.1) scope.2

def wideEnter (localBytes : Nat) := (callerEnter localBytes).map wideFrameOp
def wideLeave (localBytes : Nat) := (callerLeave localBytes).map wideFrameOp

set_option maxRecDepth 16384 in
theorem compressorFrame_decodes :
    (Crypto.SHA512SeedImage.RISCV64.blocks.take 14).mapM decodeChunk = some (wideEnter 640) ∧
      (Crypto.SHA512SeedImage.RISCV64.blocks.drop (Crypto.SHA512SeedImage.RISCV64.blocks.length - 15)).mapM decodeChunk = some (wideLeave 640) := by
  decide +kernel

private theorem enter_frame_ops (localBytes : Nat) : (callerEnter localBytes).all frameOp = true := by
  simp [callerEnter, frameOp, Crypto.Poly1305.RISCV64.scalar, List.all_map]

theorem wideEnter_effect (s : CPU) (localBytes : Nat) :
    let out := execute (wideEnter localBytes) s
    out.regs = (s.put 2#5 (reservedStack s localBytes)).regs ∧
      out.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 := by
  have rel := FrameDataEqual.run (s := s) (t := s) ⟨rfl, rfl⟩ (callerEnter localBytes)
    (enter_frame_ops localBytes)
  have known := caller_enter_execution s localBytes
  exact ⟨rel.1.trans known.1, rel.2.trans known.2.2⟩


private theorem leave_frame_ops (localBytes : Nat) : (callerLeave localBytes).all frameOp = true := by
  simp [callerLeave, frameOp, Crypto.Poly1305.RISCV64.scalar, List.all_map]

private theorem leave_ends_ret (localBytes : Nat) :
    ∃ body, callerLeave localBytes = body ++ [scalar .ret 2] := by
  let front := frameSlots.map (fun slot => scalar (.load .double slot.register 2#5 (savedOffset localBytes slot)) 2)
  let release := scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (localBytes + 112))) 2
  exact ⟨front ++ [release], by simp [callerLeave, front, release, List.append_assoc]; rfl⟩

private theorem ends_ret_pc (s : CPU) (code : List Op)
    (hasReturn : ∃ body, code = body ++ [scalar .ret 2]) :
    (execute code s).pc = (execute code s).reg 1#5 &&& ~~~(1#64) := by
  obtain ⟨body, rfl⟩ := hasReturn
  rw [execute_append]
  rfl

attribute [local irreducible] reloadedFrame

set_option maxHeartbeats 2000000 in
theorem wideLeave_effect (s : CPU) (localBytes : Nat) :
    let out := execute (wideLeave localBytes) s
    out.reg 2#5 = s.reg 2#5 + BitVec.ofNat 64 (localBytes + 112) ∧
      out.pc = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 localBytes) &&& ~~~(1#64) ∧
      out.mem = s.mem ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = s.mem.read64 (frameSlotAddress localBytes s slot)) := by
  let wide := execute (wideLeave localBytes) s
  let narrow := execute (callerLeave localBytes) s
  have rel : FrameDataEqual wide narrow :=
    FrameDataEqual.run (s := s) (t := s) ⟨rfl, rfl⟩ (callerLeave localBytes) (leave_frame_ops localBytes)
  have regs (r : Reg) : wide.reg r = narrow.reg r := by simp [CPU.reg, rel.1]
  have wideRet : ∃ body, wideLeave localBytes = body ++ [scalar .ret 2] := by
    obtain ⟨body, bounds⟩ := leave_ends_ret localBytes
    exact ⟨body.map wideFrameOp, by rw [wideLeave, bounds, List.map_append]; rfl⟩
  have pc := (ends_ret_pc s _ wideRet).trans
    ((congrArg (fun ra => ra &&& ~~~(1#64)) (regs 1#5)).trans
      ((ends_ret_pc s _ (leave_ends_ret localBytes)).symm.trans (caller_return_pc localBytes s)))
  have mem : narrow.mem = s.mem := by
    change (execute (callerLeave localBytes) s).mem = _
    rw [caller_leave_execution]
    exact reloaded_memory localBytes s
  exact ⟨(regs _).trans (caller_return_stack _ _), pc, rel.2.trans mem,
    fun slot present => (regs _).trans (caller_return_slot _ _ slot present)⟩

end Crypto.SHA512Block.RISCV64
