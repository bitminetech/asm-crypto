import Proofs.BlsG1Uncompress.RISCVInfinityStores

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def infinityJump : Op := insn (.jump 214) 2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_jump_checked : checkFragment 0xd4 [infinityJump] = true := by decide +kernel

theorem infinity_jump_linked {base : Addr} (s : CPU) (pc : s.pc = base + 0xd4#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s (observations [infinityJump] s) (execute [infinityJump] s) := by
  apply fragment_replay infinity_jump_checked pc image entry
  apply DataGrants.no_memory
  decide +kernel

theorem infinity_jump_effect (s : CPU) :
    execute [infinityJump] s = {s with pc := s.pc + 214#64} := rfl

theorem infinity_jump_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xd4#64) (pcT : t.pc = base + 0xd4#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute [infinityJump] s) ∧
      Replay base t events (execute [infinityJump] t) ∧
      (execute [infinityJump] s).pc = base + 0x1aa#64 ∧
      (execute [infinityJump] t).pc = base + 0x1aa#64 := by
  have trace : observations [infinityJump] s = observations [infinityJump] t := by
    simp [observations, infinityJump, insn, Op.accesses, scalar, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, pcS, pcT]
  refine ⟨observations [infinityJump] s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), infinity_jump_linked s pcS imageS entryS, ?_, ?_, ?_⟩
  · rw [trace]; exact infinity_jump_linked t pcT imageT entryT
  · rw [infinity_jump_effect]; simp [pcS, BitVec.add_assoc]
  · rw [infinity_jump_effect]; simp [pcT, BitVec.add_assoc]

end Crypto.BlsG1Uncompress.RISCV64
