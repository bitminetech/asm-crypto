import Proofs.KzgG1Lincomb.RISCVArgs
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

theorem initStart_public (pc : s.pc = t.pc) :
    observations initStart s = observations initStart t ∧ (observations initStart s).length = 4 := by
  simp (config := {decide := true}) [initStart_bytes,initStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem initStart_grants : DataGrants initStart s := by
  rw [initStart_bytes]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem initGuard_public (pc : s.pc = t.pc) :
    observations initGuard s = observations initGuard t ∧ (observations initGuard s).length = 1 := by
  simp (config := {decide := true}) [initGuard_bytes,initGuardOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem initGuard_grants : DataGrants initGuard s := by
  rw [initGuard_bytes]
  exact ⟨rfl,trivial⟩

theorem convertStart_public (pc : s.pc = t.pc) :
    observations convertStart s = observations convertStart t ∧ (observations convertStart s).length = 1 := by
  simp (config := {decide := true}) [convertStart_bytes,convertStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem convertStart_grants : DataGrants convertStart s := by
  rw [convertStart_bytes]
  exact ⟨rfl,trivial⟩

theorem convertArgs_public (pc : s.pc = t.pc) :
    observations convertArgs s = observations convertArgs t ∧ (observations convertArgs s).length = 3 := by
  simp (config := {decide := true}) [convertArgs_bytes,convertArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem convertArgs_grants : DataGrants convertArgs s := by
  rw [convertArgs_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem convertNext_public (pc : s.pc = t.pc) :
    observations convertNext s = observations convertNext t ∧ (observations convertNext s).length = 2 := by
  simp (config := {decide := true}) [convertNext_bytes,convertNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem convertNext_grants : DataGrants convertNext s := by
  rw [convertNext_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem scanStart_public (pc : s.pc = t.pc) :
    observations scanStart s = observations scanStart t ∧ (observations scanStart s).length = 3 := by
  simp (config := {decide := true}) [scanStart_bytes,scanStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem scanStart_grants : DataGrants scanStart s := by
  rw [scanStart_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem scanWindow_public (pc : s.pc = t.pc) :
    observations scanWindow s = observations scanWindow t ∧ (observations scanWindow s).length = 2 := by
  simp (config := {decide := true}) [scanWindow_bytes,scanWindowOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem scanWindow_grants : DataGrants scanWindow s := by
  rw [scanWindow_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem scanNext_public (pc : s.pc = t.pc) :
    observations scanNext s = observations scanNext t ∧ (observations scanNext s).length = 2 := by
  simp (config := {decide := true}) [scanNext_bytes,scanNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem scanNext_grants : DataGrants scanNext s := by
  rw [scanNext_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem scanMore_public (pc : s.pc = t.pc) :
    observations scanMore s = observations scanMore t ∧ (observations scanMore s).length = 1 := by
  simp (config := {decide := true}) [scanMore_bytes,scanMoreOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem scanMore_grants : DataGrants scanMore s := by
  rw [scanMore_bytes]
  exact ⟨rfl,trivial⟩

theorem scanEnd_public (pc : s.pc = t.pc) :
    observations scanEnd s = observations scanEnd t ∧ (observations scanEnd s).length = 1 := by
  simp (config := {decide := true}) [scanEnd_bytes,scanEndOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem scanEnd_grants : DataGrants scanEnd s := by
  rw [scanEnd_bytes]
  exact ⟨rfl,trivial⟩

theorem clearStart_public (pc : s.pc = t.pc) :
    observations clearStart s = observations clearStart t ∧ (observations clearStart s).length = 3 := by
  simp (config := {decide := true}) [clearStart_bytes,clearStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem clearStart_grants : DataGrants clearStart s := by
  rw [clearStart_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem clearArgs_public (pc : s.pc = t.pc) :
    observations clearArgs s = observations clearArgs t ∧ (observations clearArgs s).length = 4 := by
  simp (config := {decide := true}) [clearArgs_bytes,clearArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem clearArgs_grants : DataGrants clearArgs s := by
  rw [clearArgs_bytes]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem clearNext_public (pc : s.pc = t.pc) :
    observations clearNext s = observations clearNext t ∧ (observations clearNext s).length = 3 := by
  simp (config := {decide := true}) [clearNext_bytes,clearNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem clearNext_grants : DataGrants clearNext s := by
  rw [clearNext_bytes]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem bucketStart_public (pc : s.pc = t.pc) :
    observations bucketStart s = observations bucketStart t ∧ (observations bucketStart s).length = 1 := by
  simp (config := {decide := true}) [bucketStart_bytes,bucketStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem bucketStart_grants : DataGrants bucketStart s := by
  rw [bucketStart_bytes]
  exact ⟨rfl,trivial⟩

theorem bucketArgs_public (pc : s.pc = t.pc) :
    observations bucketArgs s = observations bucketArgs t ∧ (observations bucketArgs s).length = 7 := by
  simp (config := {decide := true}) [bucketArgs_bytes,bucketArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem bucketArgs_grants : DataGrants bucketArgs s := by
  rw [bucketArgs_bytes]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem bucketCopy_public (pc : s.pc = t.pc) :
    observations bucketCopy s = observations bucketCopy t ∧ (observations bucketCopy s).length = 1 := by
  simp (config := {decide := true}) [bucketCopy_bytes,bucketCopyOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem bucketCopy_grants : DataGrants bucketCopy s := by
  rw [bucketCopy_bytes]
  exact ⟨rfl,trivial⟩

theorem bucketNext_public (pc : s.pc = t.pc) :
    observations bucketNext s = observations bucketNext t ∧ (observations bucketNext s).length = 2 := by
  simp (config := {decide := true}) [bucketNext_bytes,bucketNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem bucketNext_grants : DataGrants bucketNext s := by
  rw [bucketNext_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem runningStart_public (pc : s.pc = t.pc) :
    observations runningStart s = observations runningStart t ∧ (observations runningStart s).length = 1 := by
  simp (config := {decide := true}) [runningStart_bytes,runningStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem runningStart_grants : DataGrants runningStart s := by
  rw [runningStart_bytes]
  exact ⟨rfl,trivial⟩

theorem runningArgs_public (pc : s.pc = t.pc) :
    observations runningArgs s = observations runningArgs t ∧ (observations runningArgs s).length = 6 := by
  simp (config := {decide := true}) [runningArgs_bytes,runningArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem runningArgs_grants : DataGrants runningArgs s := by
  rw [runningArgs_bytes]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem partialArgs_public (pc : s.pc = t.pc) :
    observations partialArgs s = observations partialArgs t ∧ (observations partialArgs s).length = 4 := by
  simp (config := {decide := true}) [partialArgs_bytes,partialArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem partialArgs_grants : DataGrants partialArgs s := by
  rw [partialArgs_bytes]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem runningNext_public (pc : s.pc = t.pc) :
    observations runningNext s = observations runningNext t ∧ (observations runningNext s).length = 2 := by
  simp (config := {decide := true}) [runningNext_bytes,runningNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem runningNext_grants : DataGrants runningNext s := by
  rw [runningNext_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem totalArgs_public (pc : s.pc = t.pc) :
    observations totalArgs s = observations totalArgs t ∧ (observations totalArgs s).length = 4 := by
  simp (config := {decide := true}) [totalArgs_bytes,totalArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem totalArgs_grants : DataGrants totalArgs s := by
  rw [totalArgs_bytes]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem totalGuard_public (pc : s.pc = t.pc) :
    observations totalGuard s = observations totalGuard t ∧ (observations totalGuard s).length = 1 := by
  simp (config := {decide := true}) [totalGuard_bytes,totalGuardOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem totalGuard_grants : DataGrants totalGuard s := by
  rw [totalGuard_bytes]
  exact ⟨rfl,trivial⟩

theorem twiceStart_public (pc : s.pc = t.pc) :
    observations twiceStart s = observations twiceStart t ∧ (observations twiceStart s).length = 2 := by
  simp (config := {decide := true}) [twiceStart_bytes,twiceStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem twiceStart_grants : DataGrants twiceStart s := by
  rw [twiceStart_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem twiceArgs_public (pc : s.pc = t.pc) :
    observations twiceArgs s = observations twiceArgs t ∧ (observations twiceArgs s).length = 4 := by
  simp (config := {decide := true}) [twiceArgs_bytes,twiceArgsOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem twiceArgs_grants : DataGrants twiceArgs s := by
  rw [twiceArgs_bytes]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem twiceNext_public (pc : s.pc = t.pc) :
    observations twiceNext s = observations twiceNext t ∧ (observations twiceNext s).length = 2 := by
  simp (config := {decide := true}) [twiceNext_bytes,twiceNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem twiceNext_grants : DataGrants twiceNext s := by
  rw [twiceNext_bytes]
  exact ⟨rfl,rfl,trivial⟩

theorem restart_public (pc : s.pc = t.pc) :
    observations restart s = observations restart t ∧ (observations restart s).length = 1 := by
  simp (config := {decide := true}) [restart_bytes,restartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem restart_grants : DataGrants restart s := by
  rw [restart_bytes]
  exact ⟨rfl,trivial⟩

theorem success_public (pc : s.pc = t.pc) :
    observations success s = observations success t ∧ (observations success s).length = 1 := by
  simp (config := {decide := true}) [success_bytes,successOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem success_grants : DataGrants success s := by
  rw [success_bytes]
  exact ⟨rfl,trivial⟩

#print axioms bucketArgs_public
end Crypto.Kzg.G1Lincomb.RISCV64
