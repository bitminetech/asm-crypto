import Proofs.P256PointLoad.X86Paths
import Proofs.Poly1305.RISCV64Fragments
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.X86Setup
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.P256.PointLoad

set_option maxRecDepth 17500
set_option maxHeartbeats 9000000

def copyOffsets : List (Nat × Nat) := [(40, 64), (48, 72), (56, 80), (64, 88)]

namespace X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (q_trunc)

def copyPiece (source target : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .r15 (BitVec.ofNat 64 source))), 4⟩,
   ⟨.mov .q (.mem (fromReg .rbx (BitVec.ofNat 64 target))) (.reg .rax), 4⟩]

def copyOne : List Instr := copyOffsets.flatMap fun pos => copyPiece pos.1 pos.2

theorem copy_checked : checkPath 0x100 copyOne = true := by decide +kernel

def copyMemory (s : Cpu) (m : Mem) (pos : Nat × Nat) : Mem :=
  m.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 pos.2)
    (m.readSize .q (s.regs.get .r15 + BitVec.ofNat 64 pos.1))

theorem copy_piece_effect (s : Cpu) (source target : Nat) (live : s.ms = none) :
    execute (copyPiece source target) s =
      {s with
        mem := copyMemory s s.mem (source, target)
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .r15 + BitVec.ofNat 64 source))
        rip := s.rip + 8#64} := by
  simp only [copyPiece, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp (config := {decide := true}) [copyMemory, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    fromReg, Regs.get_set_ne, Value.writeView, q_trunc, BitVec.add_assoc]

structure CopyView (s out : Cpu) : Prop where
  rip : out.rip = s.rip + 32#64
  memory : out.mem = copyOffsets.foldl (copyMemory s) s.mem
  preserved : ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r
  running : out.ms = none

theorem copy_effect (s : Cpu) (live : s.ms = none) : CopyView s (execute copyOne s) := by
  simp only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Crypto.Poly1305.X86_64.execute_append]
  simp (config := {decide := true}) only [copy_piece_effect, live]
  constructor <;> simp (config := {decide := true}) [copyOffsets, copyMemory, Regs.get_set_ne,
    Ne.symm, BitVec.add_assoc, live]
  intro r distinct
  simp [Regs.get_set_ne, Ne.symm distinct]

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Memory)
open Crypto.Poly1305.RISCV64 (Op execute scalar checkFragment)


def copyPiece (source target : Nat) : List Op :=
  [scalar (.load .double 5 27 (BitVec.ofNat 64 source)) 4,
   scalar (.store .double 5 9 (BitVec.ofNat 64 target)) 4]

def copyOne : List Op := copyOffsets.flatMap fun pos => copyPiece pos.1 pos.2

theorem copy_checked : checkFragment PointLoadImage.RISCV64.instructions 0x346 copyOne = true := by decide +kernel

def copyMemory (s : CPU) (m : Memory) (pos : Nat × Nat) : Memory :=
  m.write64 (s.reg 9 + BitVec.ofNat 64 pos.2) (m.read64 (s.reg 27 + BitVec.ofNat 64 pos.1))

theorem copy_piece_effect (s : CPU) (source target : Nat) :
    execute (copyPiece source target) s =
      {s with
        mem := copyMemory s s.mem (source, target)
        regs := (s.put 5 (s.mem.read64 (s.reg 27 + BitVec.ofNat 64 source))).regs
        pc := s.pc + 8#64} := by
  simp (config := {decide := true}) [copyPiece, copyMemory, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, CPU.advance, CPU.write, CPU.put, CPU.reg, BitVec.add_assoc]

structure CopyView (s out : CPU) : Prop where
  pc : out.pc = s.pc + 32#64
  memory : out.mem = copyOffsets.foldl (copyMemory s) s.mem
  preserved : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

private theorem copy_execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

theorem copy_effect (s : CPU) : CopyView s (execute copyOne s) := by
  simp only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    copy_execute_append, copy_piece_effect]
  constructor <;> simp (config := {decide := true}) [copyOffsets, copyMemory, CPU.reg, CPU.put, BitVec.add_assoc, Ne.symm]
  intro r distinct
  have off : 5 ≠ r.toNat := fun h => distinct (BitVec.eq_of_toNat_eq (by simpa using h.symm))
  simp [Vector.getElem_set, off]

end RISCV64
end Crypto.P256.PointLoad
