import Proofs.BlsFpPow.X86StandardPublicDigit

namespace Crypto.BlsFpPow.X86_64.Standard
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)
open Crypto.BlsFpPow.X86_64 (movingCopy)

theorem round_copy_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base}
    (same : SamePublic a b) {s t : Cpu}
    (left : ActiveAccumulator a s 1 power) (right : ActiveAccumulator b t 1 power)
    (pcS : s.rip = base + 548#64) (pcT : t.rip = base + 548#64) :
    publicEvents roundCopyPointers s = publicEvents roundCopyPointers t ∧ roundCopyEvents s = roundCopyEvents t := by
  have x := round_copy_pointers s left.frame.active
  have y := round_copy_pointers t right.frame.active
  have pc := pcS.trans pcT.symm
  have stack := left.frame.stack.trans (same.local_stack.trans right.frame.stack.symm)
  have setup : publicEvents roundCopyPointers s = publicEvents roundCopyPointers t := by
    apply pure_observe _ (by decide +kernel) pc x.active y.active
    intro op h state
    simp only [roundCopyPointers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have copy := moving_copy_public 6 x.active y.active (by rw [x.pc, y.pc, pc])
    (by rw [x.source, y.source, stack]) (by rw [x.destination, y.destination, stack])
  exact ⟨setup, by rw [roundCopyEvents, roundCopyEvents, setup, copy]⟩

theorem round_copy_count (s : Cpu) : (roundCopyEvents s).length = 26 := by
  simp only [roundCopyEvents, List.length_append, observation_count]
  rfl

end Crypto.BlsFpPow.X86_64.Standard
