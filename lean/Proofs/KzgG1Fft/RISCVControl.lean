import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Fft.RISCVOperations

namespace Crypto.Kzg.G1Fft.RISCV64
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

theorem start_effect (s : CPU) :
    Control s (execute start s) 6#64
      (1#64) (s.reg 18#5 >>> 1) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,start_bytes,startOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

theorem stageGuard_effect (s : CPU) :
    Control s (execute stageGuard s) (if s.reg 22#5 = 0#64 then 138#64 else 4#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,stageGuard_bytes,stageGuardOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem reset_effect (s : CPU) :
    Control s (execute reset s) 2#64
      (s.reg 21#5) (s.reg 22#5) (0#64) := by
  simp (config := {decide := true}) [Control,reset_bytes,resetOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

theorem pairNext_effect (s : CPU) :
    Control s (execute pairNext s) (if s.reg 23#5 + 1#64 < (s.reg 18#5 >>> 1) then (-114#64) else 10#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5 + 1#64) := by
  simp (config := {decide := true}) [Control,pairNext_bytes,pairNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem stageNext_effect (s : CPU) :
    Control s (execute stageNext s) (-130#64)
      (s.reg 21#5 + s.reg 21#5) (s.reg 22#5 >>> 1) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,stageNext_bytes,stageNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

end Crypto.Kzg.G1Fft.RISCV64
