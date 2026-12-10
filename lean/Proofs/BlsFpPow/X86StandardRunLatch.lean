import Proofs.BlsFpPow.X86StandardAccumulatorFacts

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

theorem loop_latch_grants (phase : LoopLatch) (a : Authority) (s : Cpu) : DataGrants a phase.code s := by
  cases phase <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def latchDestination : LoopLatch → Val
  | .first => 651#64
  | .round => 430#64

set_option maxRecDepth 17000 in
theorem run_latch_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (i : Fin 96) (power : Nat) (phase : LoopLatch)
    (current : Accumulator c s power) (pc : s.rip = base + BitVec.ofNat 64 phase.offset)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (publicEvents phase.code s) (execute phase.code s) ∧
      Accumulator c (execute phase.code s) power ∧
      (execute phase.code s).rip = base + (if i.val = 0 then 651#64 else 430#64) ∧
      (0 < i.val → (execute phase.code s).regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  have reach : s.rip + 10#64 + phase.displacement =
      base + latchDestination phase := by
    cases phase <;> rw [pc] <;> simp [LoopLatch.offset, LoopLatch.displacement, latchDestination, BitVec.add_assoc]
  have target : canonical (s.rip + 10#64 + phase.displacement) = true := by
    rw [reach]
    cases phase
    · change canonical (base + BitVec.ofNat 64 651) = true
      exact (c.wrapperRights.code 651 (by cases accelerated <;> decide +kernel)).1
    · change canonical (base + BitVec.ofNat 64 430) = true
      exact (c.wrapperRights.code 430 (by cases accelerated <;> decide +kernel)).1
  have result := latch_effect phase s i current.frame.active index target
  have frame : TableFrame c (execute phase.code s) :=
    current.frame.move result.live result.memory (result.other .rsp (by decide))
      (result.other .rbx (by decide)) (result.other .rbp (by decide))
  have trace := replay_fragment_events (loop_latch_checked accelerated phase) pc code c.wrapperRights
    (loop_latch_grants phase c.authority s) result.live
  refine ⟨trace, current.move frame result.memory, ?_, ?_⟩
  · rw [result.pc, pc]
    cases phase <;> by_cases zero : i.val = 0 <;>
      simp [LoopLatch.taken, LoopLatch.offset, LoopLatch.displacement, zero, Nat.pos_iff_ne_zero, BitVec.add_assoc]
  · intro positive
    rw [result.count, index]
    calc
      BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1 + 1) - 1#64 := by
        rw [Nat.sub_add_cancel positive]
      _ = _ := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

end Crypto.BlsFpPow.X86_64.Standard
