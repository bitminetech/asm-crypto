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

theorem start_public (pc : s.pc = t.pc) :
    observations start s = observations start t ∧ (observations start s).length = 2 := by
  simp (config := {decide := true}) [start_bytes,startOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem stageGuard_public (pc : s.pc = t.pc) :
    observations stageGuard s = observations stageGuard t ∧ (observations stageGuard s).length = 1 := by
  simp (config := {decide := true}) [stageGuard_bytes,stageGuardOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem reset_public (pc : s.pc = t.pc) :
    observations reset s = observations reset t ∧ (observations reset s).length = 1 := by
  simp (config := {decide := true}) [reset_bytes,resetOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem pairNext_public (pc : s.pc = t.pc) :
    observations pairNext s = observations pairNext t ∧ (observations pairNext s).length = 3 := by
  simp (config := {decide := true}) [pairNext_bytes,pairNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem stageNext_public (pc : s.pc = t.pc) :
    observations stageNext s = observations stageNext t ∧ (observations stageNext s).length = 3 := by
  simp (config := {decide := true}) [stageNext_bytes,stageNextOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

theorem copyStart_public (pc : s.pc = t.pc) :
    observations copyStart s = observations copyStart t ∧ (observations copyStart s).length = 2 := by
  simp (config := {decide := true}) [copyStart_bytes,copyStartOps,pc,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance]

def FixedTrace (a : List Op) := ∀ {s t : CPU}, s.pc = t.pc →
    observations a s = observations a t ∧ (observations a s).length = a.length

theorem fixed_cons {op : Op} {a : List Op}
    (fetch : ∀ s, op.accesses s = [Access.fetch s.pc op.width])
    (next : ∀ s, (op.step s).pc = s.pc + BitVec.ofNat 64 op.width) (h : FixedTrace a) :
    FixedTrace (op :: a) := by
  intro s t pc
  have hp : (op.step s).pc = (op.step t).pc := by rw [next,next,pc]
  obtain ⟨e,n⟩ := h hp
  simp only [observations,fetch,pc,e,List.length_cons]
  rw [e] at n
  simp [n]

theorem indices_public (pc : s.pc = t.pc) :
    observations indices s = observations indices t ∧ (observations indices s).length = 14 := by
  rw [indices_bytes]
  have h : FixedTrace indicesOps := by
    unfold indicesOps
    repeat' apply fixed_cons (fun _ => rfl) (fun _ => rfl)
    exact fun _ => ⟨rfl,rfl⟩
  exact h pc

end Crypto.Kzg.G1Fft.RISCV64
