import Proofs.BlsFpPow.X86StandardPublicSeed
import Proofs.BlsFpPow.X86PublicControl

namespace Crypto.BlsFpPow.X86_64.Standard
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)
open Crypto.BlsFpPow.X86_64 (pure_branch_observation)
open Crypto.Poly1305.X86_64 (localAccesses)

theorem table_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute tableArgs s).ms = none) (liveT : (execute tableArgs t).ms = none) :
    publicEvents tableArgs s = publicEvents tableArgs t := by
  apply pure_observe _ (by decide +kernel) pc liveS liveT
  intro op h state
  simp only [tableArgs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem square_args_public (site : SquareSite) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute (squareArgs site) s).ms = none) (liveT : (execute (squareArgs site) t).ms = none) :
    publicEvents (squareArgs site) s = publicEvents (squareArgs site) t := by
  fin_cases site <;> apply pure_observe _ (by decide +kernel) pc liveS liveT <;>
    intro op h state <;>
    simp [squareArgs] at h <;>
    rcases h with rfl | rfl | rfl <;> rfl

theorem round_args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute roundPointers s).ms = none) (liveT : (execute roundPointers t).ms = none) :
    publicEvents roundPointers s = publicEvents roundPointers t := by
  apply pure_observe _ (by decide +kernel) pc liveS liveT
  intro op h state
  simp only [roundPointers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem round_latch_public (phase : LoopLatch) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : (execute phase.code s).ms = none) (liveT : (execute phase.code t).ms = none) :
    publicEvents phase.code s = publicEvents phase.code t := by
  apply pure_branch_observation [Crypto.Poly1305.X86_64.subtractSmall .r12 1#64] phase.branch
    (by decide +kernel) _ _ pc liveS liveT
  · intro op h state
    obtain rfl := List.mem_singleton.mp h
    rfl
  · cases phase <;> intro state <;> rfl

end Crypto.BlsFpPow.X86_64.Standard
