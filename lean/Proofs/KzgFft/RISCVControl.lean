import Proofs.KzgFft.RISCVIndices

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar)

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
    Control s (runCode start s) 6#64
      (0#64) (s.reg 18#5 >>> 1) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,start_bytes,startOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

theorem stageGuard_effect (s : CPU) :
    Control s (runCode stageGuard s) (if s.reg 22#5 = 0#64 then 160#64 else 4#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,stageGuard_bytes,stageGuardOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem reset_effect (s : CPU) :
    Control s (runCode reset s) 2#64
      (s.reg 21#5) (s.reg 22#5) (0#64) := by
  simp (config := {decide := true}) [Control,reset_bytes,resetOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

theorem pairNext_effect (s : CPU) :
    Control s (runCode pairNext s) (if s.reg 23#5 + 1#64 < (s.reg 18#5 >>> 1) then (-136#64) else 10#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5 + 1#64) := by
  simp (config := {decide := true}) [Control,pairNext_bytes,pairNextOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem stageNext_effect (s : CPU) :
    Control s (runCode stageNext s) (-152#64)
      (s.reg 21#5 + 1#64) (s.reg 22#5 >>> 1) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,stageNext_bytes,stageNextOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

theorem inverseGuard_effect (s : CPU) :
    Control s (runCode inverseGuard s) (if s.reg 20#5 = 0#64 then 88#64 else 4#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5) := by
  simp (config := {decide := true}) [Control,inverseGuard_bytes,inverseGuardOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scaleStart_effect (s : CPU) :
    Control s (runCode scaleStart s) 2#64
      (s.reg 21#5) (s.reg 22#5) (0#64) := by
  simp (config := {decide := true}) [Control,scaleStart_bytes,scaleStartOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

theorem scaleNext_effect (s : CPU) :
    Control s (runCode scaleNext s) (if s.reg 23#5 + 1#64 < s.reg 18#5 then (-44#64) else 6#64)
      (s.reg 21#5) (s.reg 22#5) (s.reg 23#5 + 1#64) := by
  simp (config := {decide := true}) [Control,scaleNext_bytes,scaleNextOps,runCode,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

end Crypto.Kzg.Fft.RISCV64
