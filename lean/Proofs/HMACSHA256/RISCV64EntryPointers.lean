import Proofs.HMACSHA256.RISCV64KeyPointers
import Proofs.HMACSHA256.RISCV64Guard

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64

set_option maxRecDepth 8192

theorem guard_pointers {s out : CPU} (run : runGuard s = some out) : PreservesPointers s out := by
  obtain ⟨limit, first, sub, second⟩ := guard_decoded
  rw [runGuard, limit, first, sub, second] at run
  simp only [Bind.bind, Option.bind_some] at run
  split at run
  · cases run
    exact (((key_pointer_step _ s (by decide)).trans (key_pointer_step _ _ (by decide))).trans
      (key_pointer_step _ _ (by decide))).trans (key_pointer_step _ _ (by decide))
  · cases run
    exact (key_pointer_step _ s (by decide)).trans (key_pointer_step _ _ (by decide))

private theorem entry_word_pointers {s out : CPU} (ran : runWordCycle entry 0xda s = some out) :
    PreservesPointers s out := by
  have first : ∃ ops, decodeRange entry 0xda 2 = some ops := by
    exact ⟨_, rfl⟩
  obtain ⟨first, actual⟩ := first
  have firstSafe : first.all key_pointer_safe = true := by
    have h : ((decodeRange entry 0xda 2).map fun code => code.all key_pointer_safe).getD false = true := by decide +kernel
    simpa only [actual, Option.map_some, Option.getD_some] using h
  let checked := runOps first s
  have headFrame := key_pointer_ops first s firstSafe
  by_cases body : checked.pc = s.pc + 6#64
  · have suffix : runRange entry 0xe0 6 checked = some out := by
      simpa only [runWordCycle, actual, Bind.bind, Option.bind, Option.bind_some, show (runOps first s).pc = s.pc + 6#64 from body,
        if_true, runRange, Option.map_eq_bind, Bind.bind, Option.bind, Function.comp_def, pure] using ran
    exact headFrame.trans (range_pointers (by decide +kernel) suffix)
  · have finish : checked = out := by
      simpa only [runWordCycle, actual, Bind.bind, Option.bind, Option.bind_some, show ¬(runOps first s).pc = s.pc + 6#64 from body,
        if_false, pure, Option.some.injEq] using ran
    exact finish ▸ headFrame

private theorem entry_byte_pointers {s out : CPU} (ran : runByteCycle entry 0xf0 s = some out) :
    PreservesPointers s out := by
  have first : ∃ ops, decodeRange entry 0xf0 1 = some ops := by
    exact ⟨_, rfl⟩
  obtain ⟨first, actual⟩ := first
  have firstSafe : first.all key_pointer_safe = true := by
    have h : ((decodeRange entry 0xf0 1).map fun code => code.all key_pointer_safe).getD false = true := by decide +kernel
    simpa only [actual, Option.map_some, Option.getD_some] using h
  let checked := runOps first s
  have headFrame := key_pointer_ops first s firstSafe
  by_cases body : checked.pc = s.pc + 4#64
  · have suffix : runRange entry 0xf4 6 checked = some out := by
      simpa only [runByteCycle, actual, Bind.bind, Option.bind, Option.bind_some, show (runOps first s).pc = s.pc + 4#64 from body,
        if_true, runRange, Option.map_eq_bind, Bind.bind, Option.bind, Function.comp_def, pure] using ran
    exact headFrame.trans (range_pointers (by decide +kernel) suffix)
  · have finish : checked = out := by
      simpa only [runByteCycle, actual, Bind.bind, Option.bind, Option.bind_some, show ¬(runOps first s).pc = s.pc + 4#64 from body,
        if_false, pure, Option.some.injEq] using ran
    exact finish ▸ headFrame

private theorem entry_word_cycles_pointers {s out : CPU} (n : Nat) (ran : wordCycles .message s n = some out) :
    PreservesPointers s out := by
  induction n generalizing out with
  | zero => simp only [wordCycles, Option.some.injEq] at ran; subst out; exact fun _ _ => rfl
  | succ n ih =>
    cases previous : wordCycles .message s n with
    | none => simp [wordCycles, previous] at ran
    | some mid =>
      have next : runWordCycle entry 0xda mid = some out := by simpa only [wordCycles, previous, Option.bind_some] using ran
      exact (ih previous).trans (entry_word_pointers next)

private theorem entry_byte_cycles_pointers {s out : CPU} (n : Nat) (ran : byteCycles .message s n = some out) :
    PreservesPointers s out := by
  induction n generalizing out with
  | zero => simp only [byteCycles, Option.some.injEq] at ran; subst out; exact fun _ _ => rfl
  | succ n ih =>
    cases previous : byteCycles .message s n with
    | none => simp [byteCycles, previous] at ran
    | some mid =>
      have next : runByteCycle entry 0xf0 mid = some out := by simpa only [byteCycles, previous, Option.bind_some] using ran
      exact (ih previous).trans (entry_byte_pointers next)

theorem entry_copy_pointers {s tail out : CPU} {words bytes : Nat}
    (word : wordCycles .message s words = some tail) (byte : byteCycles .message tail bytes = some out) :
    PreservesPointers s out :=
  (entry_word_cycles_pointers words word).trans (entry_byte_cycles_pointers bytes byte)

end Crypto.HMACSHA256.RISCV64
