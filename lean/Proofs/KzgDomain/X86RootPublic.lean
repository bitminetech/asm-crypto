import Proofs.KzgRootsOfUnity.X86Paired

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86
open Crypto.X86_64 (Event)

theorem paired_with_results {base : Val} {s t : Cpu} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (destination : s.regs.get .rdi = t.regs.get .rdi) :
    ∃ u v events, LinkedReplay base a.authority s events u ∧ LinkedReplay base b.authority t events v ∧
      Returned a u ∧ Returned b v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨_, setupA, traceA⟩ := setup_with_trace a lo hi
  obtain ⟨_, setupB, traceB⟩ := setup_with_trace b lo hi
  obtain ⟨_, headA, headB⟩ := setup_paired traceA traceB stack
  obtain ⟨_, valueA, powerA⟩ := root_value_segment a setupA
  obtain ⟨_, valueB, powerB⟩ := root_value_segment b setupB
  obtain ⟨_, rootA, rootB⟩ := power_paired setupA setupB powerA powerB stack
  obtain ⟨_, initialA, firstA⟩ := first_value_segment a valueA two
  obtain ⟨_, initialB, firstB⟩ := first_value_segment b valueB two
  have table := valueA.table.trans (destination.trans valueB.table.symm)
  rw [← first_events_public valueA.pc valueB.pc valueA.live valueB.live table] at firstB
  obtain ⟨finalA, finalB, _, loopA, loopB, endA, endB⟩ :=
    paired_loop initialA.loop_start initialB.loop_start stack destination (by decide) (by omega) fits
  obtain ⟨_, factsA, retA⟩ := finish_segment a endA
  obtain ⟨_, factsB, retB⟩ := finish_segment b endB
  have size := endA.stack.trans ((congrArg (· - 120#64) stack).trans endB.stack.symm)
  have returned : publicEvents exit finalA = publicEvents exit finalB := by
    rw [publicEvents_regular (by decide), publicEvents_regular (by decide)]
    exact Crypto.Kzg.FrInverse.X86_64.return_public 72#64 endA.live endB.live (endA.pc.trans endB.pc.symm) size
  rw [← returned] at retB
  exact ⟨_, _, _, (((headA.append rootA).append firstA).append loopA).append retA,
    (((headB.append rootB).append firstB).append loopB).append retB, factsA, factsB⟩

end Crypto.Kzg.RootsOfUnity.X86_64
