import Proofs.BlsKeyCacheFill.RISCVLimit

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def addresses : List Op := [
  scalar (.load .double 6 19 8) 4, .core (.core (.mul false 25 18 6)),
  scalar (.add 25 25 9) 2, scalar (.addi 6 0 152) 4, .core (.core (.mul false 26 18 6)),
  scalar (.load .double 6 19 16) 4, scalar (.add 26 26 6) 2, scalar (.add 26 26 19) 2]

def statusGate := [scalar (.load .double 5 26 0) 4, scalar (.branch .eq 5 0 44) 4]

theorem locate_bytes : locate = addresses ++ statusGate := by decide +kernel

def inputAt (s : CPU) := BitVec.ofNat 64 ((s.reg 18#5).toNat * (s.mem.read64 (s.reg 19#5 + 8#64)).toNat) +
    s.reg 9#5
def slotAt (s : CPU) := BitVec.ofNat 64 ((s.reg 18#5).toNat * 152) +
    s.mem.read64 (s.reg 19#5 + 16#64) + s.reg 19#5

structure Located (s t : CPU) : Prop where
  pc : t.pc = s.pc + 26#64
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  index : t.reg 18#5 = s.reg 18#5
  cache : t.reg 19#5 = s.reg 19#5
  stop : t.reg 20#5 = s.reg 20#5
  keys : t.reg 9#5 = s.reg 9#5
  input : t.reg 25#5 = inputAt s
  entry : t.reg 26#5 = slotAt s

theorem address_effect (s : CPU) : Located s (execute addresses s) := by
  constructor <;> simp (config := {decide := true}) [addresses,inputAt,slotAt,execute,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

theorem end_effect (s : CPU) :
    execute checkEnd s = s.advance (if s.reg 18#5 < s.reg 20#5 then 4 else 162) := by
  rw [bounds_bytes.2.2]
  simp (config := {decide := true}) [execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,BitVec.ult_eq_decide,BitVec.lt_def]
  split <;> simp_all <;> split <;> first | rfl | omega

end Crypto.BlsKeyCacheFill.RISCV64
