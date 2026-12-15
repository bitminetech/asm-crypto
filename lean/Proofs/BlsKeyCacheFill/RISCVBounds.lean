import Proofs.BlsKeyCacheFill.RISCVCapture
import Proofs.BlsKeyCacheFill.Bounds

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

theorem bounds_bytes :
    compareCount = [scalar (.branch .geu 5 20 6) 4] ∧
    clipEnd = [scalar (.add 20 0 5) 2] ∧
    checkEnd = [scalar (.branch .geu 18 20 162) 4] := by decide +kernel

def boundsCode (s : CPU) :=
  sumGate ++ if s.reg 20#5 < s.reg 18#5 then clipEnd else
    compareCount ++ if s.reg 20#5 ≤ s.reg 5#5 then [] else clipEnd

def bounded (s : CPU) := execute (boundsCode s) s

theorem bounds_effect (s : CPU) :
    bounded s = if s.reg 20#5 < s.reg 18#5 then (s.advance 10).put 20#5 (s.reg 5#5)
      else if s.reg 20#5 ≤ s.reg 5#5 then s.advance 10 else (s.advance 10).put 20#5 (s.reg 5#5) := by
  simp only [bounded,boundsCode,bounds_bytes.1,bounds_bytes.2.1]
  simp (config := {decide := true}) only [BitVec.lt_def,BitVec.le_def,CPU.reg]
  by_cases h : s.regs[20].toNat < s.regs[18].toNat
  all_goals by_cases k : s.regs[20].toNat ≤ s.regs[5].toNat
  all_goals
    have ge : s.regs[5].toNat < s.regs[20].toNat ↔ ¬ s.regs[20].toNat ≤ s.regs[5].toNat := by omega
    simp (config := {decide := true}) [sumGate,execute,Op.step,scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
      CPU.advance,CPU.put,CPU.reg,BitVec.ult_eq_decide,h,k,ge,BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.RISCV64
