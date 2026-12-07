import Proofs.SHA512Block.RISCV64WideFrame
import Proofs.SHA512Block.RISCV64GroupFrame
import Proofs.SHA512Block.RISCV64CounterEdge

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)

def oneBlockHeader : List Op :=
  [scalar (.branch .eq 12 0 0x58c#64) 4, scalar (.add 25 0 2) 2,
    scalar (.addi 28 0 16#64) 2]

def blockGate := oneBlockHeader.take 1
def blockSetup := oneBlockHeader.drop 1

def oneBlockTail : List Op := countdownCode 12#5 (-0x584#64)

set_option maxRecDepth 8192 in
theorem oneBlockBoundaries_decode :
    (((Crypto.SHA512SeedImage.RISCV64.blocks.drop 14).take 3).mapM decodeChunk = some oneBlockHeader) ∧
      (((Crypto.SHA512SeedImage.RISCV64.blocks.drop 417).take 2).mapM decodeChunk = some oneBlockTail) := by
  decide +kernel

theorem wideCompressorFrame_pc (s : CPU) :
    (execute (wideEnter 640) s).pc = s.pc + 56#64 := by
  have computed : ((wideEnter 640).map Op.width).sum = 56 := by decide +kernel
  rw [run_linear_pc _ _ (by decide +kernel), computed]

private theorem oneBlockHeader_shape (s : CPU) (active : s.reg 12#5 = 1#64) :
    execute oneBlockHeader s = ((s.advance 8).put 25#5 (s.reg 2#5)).put 28#5 16#64 := by
  have activeRaw : s.regs[12] = 1#64 := by simpa [CPU.reg] using active
  simp (config := {decide := true}) [oneBlockHeader, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
    CPU.advance, CPU.put, CPU.reg, activeRaw, BitVec.add_assoc]

theorem oneBlockHeader_effect (s : CPU) (active : s.reg 12#5 = 1#64) :
    let out := execute oneBlockHeader s
    out.reg 25#5 = s.reg 2#5 ∧ out.reg 28#5 = 16#64 ∧ out.pc = s.pc + 8#64 ∧
      out.mem = s.mem ∧
      ∀ r, r ≠ 25#5 → r ≠ 28#5 → out.reg r = s.reg r := by
  rw [oneBlockHeader_shape s active]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true})
  · simp (config := {decide := true})
  · intro r arg count
    rw [Crypto.RISCV64.reg_put, if_neg count, Crypto.RISCV64.reg_put,
      if_neg arg, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

theorem oneBlockTail_effect (s : CPU) (active : s.reg 12#5 = 1#64) :
    let out := execute oneBlockTail s
    out.reg 12#5 = 0#64 ∧ out.pc = s.pc + 6#64 ∧ out.mem = s.mem ∧
      (∀ r, r ≠ 12#5 → out.reg r = s.reg r) := by
  have ended := countdown_view s 12#5 (-0x584#64) (by decide) 0 (by decide) active
  exact ⟨ended.2.2.1, ended.2.2.2, ended.1, ended.2.1⟩

end Crypto.SHA512Block.RISCV64
