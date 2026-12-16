import Proofs.KzgExtendedCells.RISCVWrapper
import Proofs.KzgExtendedCells.RISCVSail

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2700000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar)

def padMem (s : CPU) :=
  (s.mem.write64 (s.reg 11#5) (s.mem.read64 (s.reg 10#5))).write64 (s.reg 14#5) 0

def paddedStep (s : CPU) := {((((s.put 13#5 (s.mem.read64 (s.reg 10#5))).put 10#5 (s.reg 10#5 + 8)).put
  11#5 (s.reg 11#5 + 8)).put 14#5 (s.reg 14#5 + 8)).put 15#5 (s.reg 15#5 - 1) with
  mem := padMem s
  pc := if s.reg 15#5 - 1 = 0 then s.pc + 18 else s.pc}

def advanced (s : CPU) := {((s.put 9#5 (s.reg 9#5 + 32)).put 19#5 (s.reg 19#5 + 32)).put
  20#5 (s.reg 20#5 - 1) with
  pc := if s.reg 20#5 - 1 = 0 then s.pc + 14 else s.pc - 8}

private theorem branch_step (s : CPU) (r : Reg) (d : Addr) (w : Nat) :
    (scalar (.branch .ne r 0 d) w).step s =
      {s with pc := if s.reg r = 0 then s.pc + BitVec.ofNat 64 w else s.pc + d} := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp [Op.step,scalar,Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    zero,Crypto.RISCV64.Branch.taken]
  split <;> rfl

private theorem pad_first (s : CPU) :
    runCode (padCode.take 3) s = ((s.put 13#5 (s.mem.read64 (s.reg 10#5))).write (padMem s)).advance 8 := by
  simp (config := {decide := true}) [padCode,padMem,runCode,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,BitVec.add_assoc]

private theorem pad_rest (s : CPU) :
    runCode (padCode.drop 3) s = ((((s.put 10#5 (s.reg 10#5 + 8)).put 11#5 (s.reg 11#5 + 8)).put
      14#5 (s.reg 14#5 + 8)).put 15#5 (s.reg 15#5 - 1)).advance 8 := by
  simp (config := {decide := true}) [padCode,runCode,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

theorem pad_effect (s : CPU) : runCode (padCode ++ [padBranch]) s = paddedStep s := by
  rw [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,←List.take_append_drop 3 padCode,
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,pad_first,pad_rest]
  simp only [runCode,padBranch,List.foldl_cons,List.foldl_nil]
  rw [branch_step]
  simp (config := {decide := true}) [paddedStep,CPU.put,CPU.advance,CPU.write,CPU.reg,BitVec.add_assoc]

private theorem next_body (s : CPU) : runCode nextEncode s = (((s.put 9#5 (s.reg 9#5 + 32)).put
    19#5 (s.reg 19#5 + 32)).put 20#5 (s.reg 20#5 - 1)).advance 10 := by
  simp (config := {decide := true}) [nextEncode,runCode,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

theorem next_effect (s : CPU) : runCode (nextEncode ++ [encodeBranch]) s = advanced s := by
  rw [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,next_body]
  simp only [runCode,encodeBranch,List.foldl_cons,List.foldl_nil]
  rw [branch_step]
  simp (config := {decide := true}) [advanced,CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem init_effect (s : CPU) : runCode initEncode s = (s.put 20#5 8192).advance 2 := by
  rfl

end Crypto.Kzg.ExtendedCells.RISCV64
