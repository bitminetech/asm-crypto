import Proofs.KzgG1Lincomb.RISCVCopyWord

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

theorem initWord_public (pc : s.pc = t.pc)
    (src : s.reg 28#5 = t.reg 28#5)
    (a : s.reg 5#5 = t.reg 5#5) (b : s.reg 9#5 = t.reg 9#5) :
    observations initWord s = observations initWord t ∧ (observations initWord s).length = 7 := by
  simp (config := {decide := true}) [initWord_bytes,initWordOps,pc,a,b,src,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem initWord_grants
    (r : s.mem.canRead (s.reg 28#5 + s.reg 5#5) 8 = true) (ra : (s.reg 28#5 + s.reg 5#5).toNat % 8 = 0)
    (w : s.mem.canWrite (s.reg 9#5 + s.reg 5#5) 8 = true) (wa : (s.reg 9#5 + s.reg 5#5).toNat % 8 = 0) : DataGrants initWord s := by
  rw [initWord_bytes]
  refine ⟨rfl,?_,rfl,?_,rfl,rfl,rfl,trivial⟩
  all_goals simp at ra wa
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,w,ra,wa,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]

theorem clearWord_public (pc : s.pc = t.pc)
    (src : s.reg 28#5 = t.reg 28#5)
    (a : s.reg 5#5 = t.reg 5#5) (b : s.reg 29#5 = t.reg 29#5) :
    observations clearWord s = observations clearWord t ∧ (observations clearWord s).length = 7 := by
  simp (config := {decide := true}) [clearWord_bytes,clearWordOps,pc,a,b,src,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem clearWord_grants
    (r : s.mem.canRead (s.reg 28#5 + s.reg 5#5) 8 = true) (ra : (s.reg 28#5 + s.reg 5#5).toNat % 8 = 0)
    (w : s.mem.canWrite (s.reg 29#5 + s.reg 5#5) 8 = true) (wa : (s.reg 29#5 + s.reg 5#5).toNat % 8 = 0) : DataGrants clearWord s := by
  rw [clearWord_bytes]
  refine ⟨rfl,?_,rfl,?_,rfl,rfl,rfl,trivial⟩
  all_goals simp at ra wa
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,w,ra,wa,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]

theorem bucketWord_public (pc : s.pc = t.pc)
    (src : s.reg 21#5 = t.reg 21#5)
    (a : s.reg 5#5 = t.reg 5#5) (b : s.reg 24#5 = t.reg 24#5) :
    observations bucketWord s = observations bucketWord t ∧ (observations bucketWord s).length = 7 := by
  simp (config := {decide := true}) [bucketWord_bytes,bucketWordOps,pc,a,b,src,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


theorem bucketWord_grants
    (r : s.mem.canRead (s.reg 21#5 + s.reg 5#5) 8 = true) (ra : (s.reg 21#5 + s.reg 5#5).toNat % 8 = 0)
    (w : s.mem.canWrite (s.reg 24#5 + s.reg 5#5) 8 = true) (wa : (s.reg 24#5 + s.reg 5#5).toNat % 8 = 0) : DataGrants bucketWord s := by
  rw [bucketWord_bytes]
  refine ⟨rfl,?_,rfl,?_,rfl,rfl,rfl,trivial⟩
  all_goals simp at ra wa
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,w,ra,wa,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]

#print axioms bucketWord_public
end Crypto.Kzg.G1Lincomb.RISCV64
