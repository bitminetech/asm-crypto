import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.RISCVOperations

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false

theorem initGuard_effect (s : CPU) :
    let t := execute initGuard s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 19#5 = 0#64 then 400#64 else 4#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [initGuard_bytes,initGuardOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem convertStart_effect (s : CPU) :
    let t := execute convertStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 2#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = 0#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [convertStart_bytes,convertStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem convertNext_effect (s : CPU) :
    let t := execute convertNext s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 + 1#64 < s.reg 19#5 then (-16#64) else 6#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + 1#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [convertNext_bytes,convertNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanStart_effect (s : CPU) :
    let t := execute scanStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = 32#64 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 21#5 + 36864#64 := by
  simp (config := {decide := true}) [scanStart_bytes,scanStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> exact BitVec.add_comm ..

theorem scanWindow_effect (s : CPU) :
    let t := execute scanWindow s
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = 0#64 ∧
    t.reg 23#5 = s.reg 23#5 + (-1#64) ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [scanWindow_bytes,scanWindowOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanNext_effect (s : CPU) :
    let t := execute scanNext s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 + 1#64 < s.reg 19#5 then (-16#64) else 6#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + 1#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [scanNext_bytes,scanNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanMore_effect (s : CPU) :
    let t := execute scanMore s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 23#5 ≠ 0#64 then (-26#64) else 4#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [scanMore_bytes,scanMoreOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem scanEnd_effect (s : CPU) :
    let t := execute scanEnd s
    t.mem = s.mem ∧
    t.pc = s.pc + 334#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [scanEnd_bytes,scanEndOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem clearNext_effect (s : CPU) :
    let t := execute clearNext s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 + 1#64 < 258#64 then (-38#64) else 10#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + 1#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 28#5 = s.reg 28#5 := by
  simp (config := {decide := true}) [clearNext_bytes,clearNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem bucketStart_effect (s : CPU) :
    let t := execute bucketStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 2#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = 0#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [bucketStart_bytes,bucketStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem bucketNext_effect (s : CPU) :
    let t := execute bucketNext s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 + 1#64 < s.reg 19#5 then (-68#64) else 6#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + 1#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [bucketNext_bytes,bucketNextOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem runningStart_effect (s : CPU) :
    let t := execute runningStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = 255#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [runningStart_bytes,runningStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

private theorem runningNext_first (s : CPU) :
    let t := execute [scalar (.addi 22 22 (-1#64)) 2] s
    t.mem = s.mem ∧
    t.pc = s.pc + 2#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + (-1#64) ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

private theorem runningNext_last (s : CPU) :
    let t := execute [scalar (.branch (Crypto.RISCV64.Branch.ne) 22 0 (-92#64)) 4] s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 ≠ 0#64 then (-92#64) else 4#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all
theorem runningNext_effect (s : CPU) :
    let t := execute runningNext s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 + (-1#64) ≠ 0#64 then (-90#64) else 6#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + (-1#64) ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  rw [runningNext_bytes,runningNextOps]
  let u := execute [scalar (.addi 22 22 (-1#64)) 2] s
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11⟩ := runningNext_first s
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11⟩ := runningNext_last u
  change let t := execute [scalar (.branch (Crypto.RISCV64.Branch.ne) 22 0 (-92#64)) 4] u
         t.mem = s.mem ∧
         t.pc = s.pc + (if s.reg 22#5 + (-1#64) ≠ 0#64 then (-90#64) else 6#64) ∧
         t.reg 2#5 = s.reg 2#5 ∧
         t.reg 9#5 = s.reg 9#5 ∧
         t.reg 18#5 = s.reg 18#5 ∧
         t.reg 19#5 = s.reg 19#5 ∧
         t.reg 20#5 = s.reg 20#5 ∧
         t.reg 21#5 = s.reg 21#5 ∧
         t.reg 22#5 = s.reg 22#5 + (-1#64) ∧
         t.reg 23#5 = s.reg 23#5 ∧
         t.reg 24#5 = s.reg 24#5 ∧
         t.reg 25#5 = s.reg 25#5
  dsimp only
  refine ⟨v0.trans u0,?_,v2.trans u2,v3.trans u3,v4.trans u4,v5.trans u5,v6.trans u6,v7.trans u7,v8.trans u8,v9.trans u9,v10.trans u10,v11.trans u11⟩
  rw [v1,show u.pc = _ from u1,show u.reg 22#5 = _ from u8,BitVec.add_assoc]
  split <;> rfl

theorem totalGuard_effect (s : CPU) :
    let t := execute totalGuard s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 23#5 = 0#64 then 56#64 else 4#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [totalGuard_bytes,totalGuardOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem twiceStart_effect (s : CPU) :
    let t := execute twiceStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 4#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = 8#64 ∧
    t.reg 23#5 = s.reg 23#5 + (-1#64) ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [twiceStart_bytes,twiceStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

private theorem twiceNext_first (s : CPU) :
    let t := execute [scalar (.addi 22 22 (-1#64)) 2] s
    t.mem = s.mem ∧
    t.pc = s.pc + 2#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + (-1#64) ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]

private theorem twiceNext_last (s : CPU) :
    let t := execute [scalar (.branch (Crypto.RISCV64.Branch.ne) 22 0 (-42#64)) 4] s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 ≠ 0#64 then (-42#64) else 4#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all
theorem twiceNext_effect (s : CPU) :
    let t := execute twiceNext s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.reg 22#5 + (-1#64) ≠ 0#64 then (-40#64) else 6#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 + (-1#64) ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  rw [twiceNext_bytes,twiceNextOps]
  let u := execute [scalar (.addi 22 22 (-1#64)) 2] s
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11⟩ := twiceNext_first s
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11⟩ := twiceNext_last u
  change let t := execute [scalar (.branch (Crypto.RISCV64.Branch.ne) 22 0 (-42#64)) 4] u
         t.mem = s.mem ∧
         t.pc = s.pc + (if s.reg 22#5 + (-1#64) ≠ 0#64 then (-40#64) else 6#64) ∧
         t.reg 2#5 = s.reg 2#5 ∧
         t.reg 9#5 = s.reg 9#5 ∧
         t.reg 18#5 = s.reg 18#5 ∧
         t.reg 19#5 = s.reg 19#5 ∧
         t.reg 20#5 = s.reg 20#5 ∧
         t.reg 21#5 = s.reg 21#5 ∧
         t.reg 22#5 = s.reg 22#5 + (-1#64) ∧
         t.reg 23#5 = s.reg 23#5 ∧
         t.reg 24#5 = s.reg 24#5 ∧
         t.reg 25#5 = s.reg 25#5
  dsimp only
  refine ⟨v0.trans u0,?_,v2.trans u2,v3.trans u3,v4.trans u4,v5.trans u5,v6.trans u6,v7.trans u7,v8.trans u8,v9.trans u9,v10.trans u10,v11.trans u11⟩
  rw [v1,show u.pc = _ from u1,show u.reg 22#5 = _ from u8,BitVec.add_assoc]
  split <;> rfl

theorem restart_effect (s : CPU) :
    let t := execute restart s
    t.mem = s.mem ∧
    t.pc = s.pc + (-330#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 := by
  simp (config := {decide := true}) [restart_bytes,restartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

theorem success_effect (s : CPU) :
    let t := execute success s
    t.mem = s.mem ∧
    t.pc = s.pc + 2#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 10#5 = 0#64 := by
  simp (config := {decide := true}) [success_bytes,successOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

#print axioms twiceNext_effect
end Crypto.Kzg.G1Lincomb.RISCV64
