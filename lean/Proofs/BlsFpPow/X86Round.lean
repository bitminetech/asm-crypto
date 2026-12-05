import Proofs.BlsFpPow.X86RoundProduct

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

private def latchDestination : LatchSite → Val
  | .first => 549#64
  | _ => 426#64

set_option maxRecDepth 17000 in
theorem run_latch_exact {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 96) (power : Nat)
    (phase : LatchSite) (which : phase = .first ∨ phase = .round)
    (current : Accumulator c s power) (pc : s.rip = base + BitVec.ofNat 64 phase.offset)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded x86Instructions base s) :
    WrapperReplay base c.authority s (publicEvents phase.code s) (execute phase.code s) ∧
      Accumulator c (execute phase.code s) power ∧
      (execute phase.code s).rip = base + (if i.val = 0 then 549#64 else 426#64) ∧
      (0 < i.val → (execute phase.code s).regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  have reach : s.rip + 6#64 + phase.displacement = base + latchDestination phase := by
    rcases which with rfl | rfl
    · rw [pc]
      change base + 420#64 + 6#64 + 123#64 = base + 549#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · rw [pc]
      change base + 543#64 + 6#64 + (-123#64) = base + 426#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
  have target : canonical (s.rip + 6#64 + phase.displacement) = true := by
    rw [reach]
    rcases which with rfl | rfl
    · exact (c.wrapperRights.code 549 (by decide +kernel)).1
    · exact (c.wrapperRights.code 426 (by decide +kernel)).1
  have result := latch_effect phase s i current.frame.active index target
  have frame := phase.follow_frame c i current.frame index target
  have trace := replay_fragment_events (latch_sites phase) pc code c.wrapperRights
    (phase.grants c.authority s) result.live
  refine ⟨trace, current.move frame result.memory, ?_, phase.next_index i current.frame.active index target⟩
  rw [result.pc, pc]
  rcases which with rfl | rfl
  · by_cases zero : i.val = 0 <;> simp [LatchSite.taken, LatchSite.offset, LatchSite.displacement,
      zero, BitVec.add_assoc]
  · by_cases zero : i.val = 0 <;>
      simp [LatchSite.taken, LatchSite.offset, LatchSite.displacement, zero, Nat.pos_iff_ne_zero, BitVec.add_assoc]

set_option maxRecDepth 17000 in
private theorem run_latch {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 96) (power : Nat)
    (phase : LatchSite) (which : phase = .first ∨ phase = .round)
    (current : Accumulator c s power) (pc : s.rip = base + BitVec.ofNat 64 phase.offset)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded x86Instructions base s) :
    ∃ events, WrapperReplay base c.authority s events (execute phase.code s) ∧
      Accumulator c (execute phase.code s) power ∧
      (execute phase.code s).rip = base + (if i.val = 0 then 549#64 else 426#64) ∧
      (0 < i.val → (execute phase.code s).regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨path, result⟩ := run_latch_exact c i power phase which current pc index code
  exact ⟨_, path, result⟩

set_option maxRecDepth 17000 in
theorem first_latch {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + 420#64)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded x86Instructions base s) :
    ∃ events, WrapperReplay base c.authority s events (execute LatchSite.first.code s) ∧
      Accumulator c (execute LatchSite.first.code s) power ∧
      (execute LatchSite.first.code s).rip = base + (if i.val = 0 then 549#64 else 426#64) ∧
      (0 < i.val → (execute LatchSite.first.code s).regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) :=
  run_latch c i power .first (.inl rfl) current pc index code

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem choose_round_product {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + 494#64)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded x86Instructions base s)
    (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    ∃ out events, Native base c.authority s events out ∧
      Accumulator c out (power + digit c.exponentWords.value i.val) ∧
      out.rip = base + 543#64 ∧ out.regs.get .r12 = BitVec.ofNat 64 i.val := by
  let d := digit c.exponentWords.value i.val
  let inspected := DigitSite.round.result s
  have pos : s.rip = base + BitVec.ofNat 64 DigitSite.round.offset := pc
  have target : canonical (s.rip + 27#64 + DigitSite.round.displacement) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact (c.wrapperRights.code 543 (by decide +kernel)).1
  obtain ⟨⟨_, examined⟩, nextPC, memory, _, digitRegister⟩ := DigitSite.round.replay c current.frame i index pos code target
  obtain ⟨nextFrame, remaining⟩ := DigitSite.round.follow_frame c current.frame i index target
  have found := current.move nextFrame memory
  by_cases zero : d = 0
  · change digit c.exponentWords.value i.val = 0 at zero
    refine ⟨inspected, _, Native.ofWrapper examined, ?_, ?_, remaining.trans index⟩
    · simpa only [zero, Nat.add_zero] using found
    · rw [nextPC]
      simp [DigitSite.taken, DigitSite.displacement, zero, pc, BitVec.add_assoc]
  · change digit c.exponentWords.value i.val ≠ 0 at zero
    let fieldDigit : Fin 16 := ⟨d, digit_bound ..⟩
    have reached : inspected.rip = base + BitVec.ofNat 64 521 := by
      rw [nextPC]
      simp [DigitSite.taken, zero, pc, BitVec.add_assoc]
    obtain ⟨_, multiply, result, atLatch, count⟩ := accumulator_multiply c power fieldDigit found digitRegister reached
      (examined.keeps_code c.wrapperRights code) (examined.keeps_code c.productRights child)
    exact ⟨_, _, (Native.ofWrapper examined).append multiply, result, atLatch, count.trans (remaining.trans index)⟩

theorem round_step {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 96) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + 426#64)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (code : loaded x86Instructions base s)
    (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    ∃ out events, Native base c.authority s events out ∧
      Accumulator c out (appendDigit power (digit c.exponentWords.value i.val)) ∧
      out.rip = base + (if i.val = 0 then 549#64 else 426#64) ∧
      (0 < i.val → out.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)) := by
  obtain ⟨_, four, fourth, tested, count⟩ := square_prefix c power current pc code child 4 (by decide)
  obtain ⟨out, _, choice, updated, nextPC, nextCount⟩ := choose_round_product c i (power * 16) fourth tested
    (count.trans index) (four.keeps_code c.wrapperRights code) (four.keeps_code c.productRights child)
  have stages := four.append choice
  obtain ⟨_, latch, finished, next, decrement⟩ := run_latch c i (appendDigit power (digit c.exponentWords.value i.val))
    .round (.inr rfl) updated nextPC nextCount (stages.keeps_code c.wrapperRights code)
  exact ⟨_, _, stages.append (Native.ofWrapper latch), finished, next, decrement⟩

end Crypto.BlsFpPow.X86_64
