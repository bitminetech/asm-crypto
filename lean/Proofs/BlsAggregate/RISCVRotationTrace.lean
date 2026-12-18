import Proofs.BlsAggregate.RISCVRound

set_option maxRecDepth 21000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op observations)

theorem iterate_public (s t : CPU) (pc : s.pc = t.pc) :
    observations iterate s = observations iterate t ∧ (observations iterate s).length = 3 := by
  simp (config := {decide := true}) [iterate_bytes,advance,testBack,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

def rotationTrace (s : CPU) := observations exchange s ++ observations iterate (execute exchange s)

theorem rotation_public (s t : CPU) (pc : s.pc = t.pc)
    : rotationTrace s = rotationTrace t ∧ (rotationTrace s).length = 6 := by
  obtain ⟨_,_,_,_,_,_,_,ps⟩ := exchange_effect s
  obtain ⟨_,_,_,_,_,_,_,pt⟩ := exchange_effect t
  obtain ⟨eq,len⟩ := iterate_public (execute exchange s) (execute exchange t) (by rw [ps,pt,pc])
  unfold rotationTrace
  refine ⟨?_,?_⟩
  · rw [eq,exchange_events,exchange_events,pc]
  · rw [List.length_append,len,exchange_events];rfl

#print axioms iterate_public
#print axioms rotation_public

end Crypto.BlsAggregate.RISCV64
