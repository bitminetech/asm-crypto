import Proofs.KzgG1Fft.RISCVPublic
import Proofs.KzgG1Fft.RISCVCalls
import Proofs.KzgG1Fft.RISCVCopyWord
import Proofs.KzgG1Fft.RISCVIndices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
variable {s t : Crypto.RISCV64.CPU}

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

theorem start_grants : DataGrants start s := by
  rw [start_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem stageGuard_grants : DataGrants stageGuard s := by
  rw [stageGuard_bytes]
  exact ⟨rfl,trivial⟩

theorem reset_grants : DataGrants reset s := by
  rw [reset_bytes]
  exact ⟨rfl,trivial⟩

theorem pairNext_grants : DataGrants pairNext s := by
  rw [pairNext_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem stageNext_grants : DataGrants stageNext s := by
  rw [stageNext_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem copyStart_grants : DataGrants copyStart s := by
  rw [copyStart_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem indices_grants : DataGrants indices s := by
  rw [indices_bytes]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem copy_grants
    (r : s.mem.canRead (s.reg 5#5) 8 = true) (ra : (s.reg 5#5).toNat % 8 = 0)
    (w : s.mem.canWrite (s.reg 24#5) 8 = true) (wa : (s.reg 24#5).toNat % 8 = 0) : DataGrants copy s := by
  rw [copy_bytes]
  refine ⟨?_,?_,rfl,rfl,rfl,trivial⟩
  all_goals simp (config := {decide := true}) [Access.permitted,Crypto.RISCV64.Width.bytes,r,w,ra,wa,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem productArgs_grants : DataGrants productArgs s := by
  rw [productArgs_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem negArgs_grants : DataGrants negArgs s := by
  rw [negArgs_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem diffArgs_grants : DataGrants diffArgs s := by
  rw [diffArgs_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem sumArgs_grants : DataGrants sumArgs s := by
  rw [sumArgs_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem args_grants (c : Site) :
    DataGrants (arguments c) s := by
  cases c
  · exact trivial
  · exact productArgs_grants
  · exact negArgs_grants
  · exact diffArgs_grants
  · exact sumArgs_grants

#print axioms copy_grants
#print axioms indices_grants
end Crypto.Kzg.G1Fft.RISCV64
