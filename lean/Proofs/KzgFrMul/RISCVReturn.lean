import Proofs.KzgFrMul.RISCVABI

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs wordAt)
open Crypto.X25519.Add.RISCV64 (scalar)

structure StoredResult (s out : CPU) : Prop where
  memory : out.mem = writeLimbs s.mem (s.reg 10) (accumLimbs s)
  registers : out.regs = s.regs
  pc : out.pc = s.pc + 16#64

set_option maxRecDepth 12000 in
theorem store_effect (s : CPU) : StoredResult s (execute storeCode s) := by
  constructor
  · simp [storeCode, exit, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, writeLimbs, wordAt,
      Crypto.HMACSHA256.ARM64.writeWords, accumLimbs] <;> rfl
  · rfl
  · simp [storeCode, exit, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, BitVec.add_assoc]

structure ReturnFrame (s out : CPU) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  stack : out.reg 2 = s.reg 2 + 80#64
  link : out.reg 1 = s.reg 1
  restore : ∀ slot ∈ saveRegs.zipIdx,
    out.reg slot.1 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * slot.2))

private def restoreBody : List Op := restoreCode.take 10

private def jumpBack : Op := scalar .ret 2

private theorem restore_shape : restoreCode = restoreBody ++ [jumpBack] := by decide +kernel

private theorem jump_effect (s : CPU) : jumpBack.step s = { s with pc := s.reg 1 &&& ~~~(1 : Addr) } := rfl

private theorem stop_at (s : CPU) : execute restoreCode s = jumpBack.step (execute restoreBody s) := by
  simp only [restore_shape, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

private structure Unstacked (s out : CPU) : Prop where
  memory : out.mem = s.mem
  stack : out.reg 2 = s.reg 2 + 80#64
  link : out.reg 1 = s.reg 1
  restore : ∀ slot ∈ saveRegs.zipIdx,
    out.reg slot.1 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (8 * slot.2))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem unstack_effect (s : CPU) : Unstacked s (execute restoreBody s) := by
  constructor
  case memory | stack | link =>
    simp (config := {decide := true}) [restoreBody, restoreCode, exit, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  case restore =>
    intro ⟨r, n⟩ member
    simp only [saveRegs, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil,
      false_or, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp (config := {decide := true}) [restoreBody, restoreCode, exit, execute, scalar, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Width.load]

private theorem returned {s body : CPU} (restored : Unstacked s body) : ReturnFrame s (jumpBack.step body) := by
  rw [jump_effect]
  have pc : body.reg 1 &&& ~~~(1 : Addr) = s.reg 1 &&& ~~~(1 : Addr) :=
    congrArg (fun link => link &&& ~~~(1 : Addr)) restored.link
  exact ⟨restored.memory, pc, restored.stack, restored.link, restored.restore⟩

theorem restore_effect (s : CPU) : ReturnFrame s (execute restoreCode s) :=
  (congrArg (ReturnFrame s) (stop_at s)).mpr (returned (unstack_effect s))

end Crypto.Kzg.FrMul.RISCV64
