import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgFk20.RISCVOperations

namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

def Control (s t : CPU) (offset depth stride cursor : BitVec 64) : Prop :=
  t.mem = s.mem ∧ t.pc = s.pc + offset ∧
  t.reg 2#5 = s.reg 2#5 ∧
  t.reg 8#5 = s.reg 8#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = depth ∧
  t.reg 22#5 = stride ∧
  t.reg 23#5 = cursor ∧
  t.reg 24#5 = s.reg 24#5 ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 26#5 = s.reg 26#5 ∧
  t.reg 27#5 = s.reg 27#5

theorem linearNext_effect (s : CPU) :
    Control s (execute linearNext s) (if s.reg 23#5 + 1#64 < 64#64 then (-80#64) else 10#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5 + 1#64) := by
  simp (config := {decide := true}) [Control,linearNext_bytes,linearNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem padNext_effect (s : CPU) :
    Control s (execute padNext s) (if s.reg 23#5 + 1#64 < 128#64 then (-98#64) else 10#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5 + 1#64) := by
  simp (config := {decide := true}) [Control,padNext_bytes,padNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem compressNext_effect (s : CPU) :
    Control s (execute compressNext s) (if s.reg 23#5 + 1#64 < 128#64 then (-24#64) else 10#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5 + 1#64) := by
  simp (config := {decide := true}) [Control,compressNext_bytes,compressNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega


end Crypto.Kzg.Fk20.RISCV64
