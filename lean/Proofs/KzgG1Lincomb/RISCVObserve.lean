import Proofs.KzgG1Lincomb.RISCVDigit
import Proofs.KzgG1Lincomb.RISCVCopyTrace
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
variable {s t : Crypto.RISCV64.CPU}

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

open Crypto.X25519.Invert.RISCV64 (DataGrants)

theorem scanDigit_public (pc : s.pc = t.pc)
    (src : s.reg 20#5 = t.reg 20#5)
    (a : s.reg 22#5 = t.reg 22#5) (b : s.reg 23#5 = t.reg 23#5) :
    observations scanDigit s = observations scanDigit t ∧ (observations scanDigit s).length = 5 := by
  simp (config := {decide := true}) [scanDigit_bytes,scanDigitOps,pc,a,b,src,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem scanDigit_grants (r : s.mem.canRead ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) 1 = true) : DataGrants scanDigit s := by
  rw [scanDigit_bytes]
  refine ⟨rfl,rfl,rfl,?_,rfl,trivial⟩
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,Nat.mod_one,BitVec.add_assoc,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]

theorem bucketDigit_public (pc : s.pc = t.pc)
    (src : s.reg 20#5 = t.reg 20#5)
    (a : s.reg 22#5 = t.reg 22#5) (b : s.reg 23#5 = t.reg 23#5) :
    observations bucketDigit s = observations bucketDigit t ∧ (observations bucketDigit s).length = 5 := by
  simp (config := {decide := true}) [bucketDigit_bytes,bucketDigitOps,pc,a,b,src,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem bucketDigit_grants (r : s.mem.canRead ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) 1 = true) : DataGrants bucketDigit s := by
  rw [bucketDigit_bytes]
  refine ⟨rfl,rfl,rfl,?_,rfl,trivial⟩
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,Nat.mod_one,BitVec.add_assoc,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]

#print axioms bucketDigit_public
end Crypto.Kzg.G1Lincomb.RISCV64
