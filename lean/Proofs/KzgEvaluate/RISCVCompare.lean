import Proofs.KzgEvaluate.RISCVPrelude
import Proofs.KzgEvaluate.Difference

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations)
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def rootAddr (s : CPU) := (s.reg 23#5 <<< 5) + s.reg 20#5
def unequalBits (s : CPU) := differences s.mem (rootAddr s) (s.reg 19#5)
def inspected (s : CPU) := execute compare s

theorem inspect_data (s : CPU) :
    let u := inspected s
    u.mem = s.mem ∧ u.pc = s.pc + if unequalBits s = 0#64 then 40#64 else 64#64 := by
  unfold inspected
  rw [compare_bytes]
  simp (config := {decide := true}) [compareOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,unequalBits,differences,rootAddr,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]
  split <;> simp_all

theorem inspect_stable (s : CPU) (r : BitVec 5) (lo : r < 10#5 ∨ 14#5 < r) :
    (inspected s).reg r = s.reg r := by
  have n10 : r ≠ 10#5 := by bv_omega
  have n11 : r ≠ 11#5 := by bv_omega
  have n12 : r ≠ 12#5 := by bv_omega
  have n13 : r ≠ 13#5 := by bv_omega
  have n14 : r ≠ 14#5 := by bv_omega
  rw [inspected,compare_bytes]
  simp (config := {decide := true}) [compareOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken,Crypto.RISCV64.Width.load,
    CPU.reg,CPU.put,CPU.advance,Vector.getElem_set,BitVec.toNat_inj,Ne.symm n10,Ne.symm n11,
    Ne.symm n12,Ne.symm n13,Ne.symm n14,n10,n11,n12,n13,n14]
  have a : 10 ≠ r.toNat := fun e => n10 (BitVec.eq_of_toNat_eq e.symm)
  have b : 11 ≠ r.toNat := fun e => n11 (BitVec.eq_of_toNat_eq e.symm)
  have c : 12 ≠ r.toNat := fun e => n12 (BitVec.eq_of_toNat_eq e.symm)
  have d : 13 ≠ r.toNat := fun e => n13 (BitVec.eq_of_toNat_eq e.symm)
  have e : 14 ≠ r.toNat := fun e => n14 (BitVec.eq_of_toNat_eq e.symm)
  split
  · rfl
  split <;> simp (config := {decide := true}) [a,b,c,d,e,Vector.getElem_set,BitVec.toNat_inj,Ne.symm n10,Ne.symm n11,Ne.symm n12,Ne.symm n13,Ne.symm n14,n10,n11,n12,n13,n14]

end Crypto.Kzg.Evaluate.RISCV64
