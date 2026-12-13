import Proofs.HMACSHA256.RISCV64CopyExecution
import Proofs.HMACSHA256.RISCV64Reserved

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64

set_option maxRecDepth 8192

def PreservesPointers (s out : CPU) : Prop := ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r

theorem PreservesPointers.trans {s m out : CPU} (a : PreservesPointers s m) (b : PreservesPointers m out) :
    PreservesPointers s out := fun r h => (b r h).trans (a r h)

private def destination : Op → Option Reg
  | .scalar i => i.op.destination
  | .sub d .. | .lui d .. | .jal d .. => some d

def key_pointer_safe (op : Op) : Bool := destination op != some 3#5 && destination op != some 4#5

theorem key_pointer_step (op : Op) (s : CPU) (safe : key_pointer_safe op = true) : PreservesPointers s (op.step s) := by
  intro r ptr
  have d : destination op ≠ some r := by
    simp only [key_pointer_safe, Bool.and_eq_true, bne_iff_ne] at safe
    rcases ptr with rfl | rfl
    · exact safe.1
    · exact safe.2
  have nz : r ≠ 0#5 := by rcases ptr with rfl | rfl <;> decide
  cases op with
  | scalar i => exact i.reg_unchanged s r d
  | sub dest a b compressed =>
    have neq : r ≠ dest := fun eq => d (by subst r; rfl)
    simp [Op.step, reg_advance, reg_put, neq, nz]
  | lui dest imm =>
    have neq : r ≠ dest := fun eq => d (by subst r; rfl)
    simp [Op.step, reg_advance, reg_put, neq, nz]
  | jal dest imm =>
    have neq : r ≠ dest := fun eq => d (by subst r; rfl)
    change (s.put dest (s.pc + 4#64)).reg r = _
    simp [reg_put, neq, nz]

theorem key_pointer_ops (ops : List Op) (s : CPU) (safe : ops.all key_pointer_safe = true) :
    PreservesPointers s (runOps ops s) := by
  induction ops generalizing s with
  | nil => exact fun _ _ => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (key_pointer_step op s safe.1).trans (ih (op.step s) safe.2)

theorem range_pointers {routine : Routine} {start out : CPU} {off count : Nat}
    (safe : ((decodeRange routine off count).map fun code => code.all key_pointer_safe).getD false = true)
    (ran : runRange routine off count start = some out) : PreservesPointers start out := by
  cases decode : decodeRange routine off count with
  | none => simp [runRange, decode] at ran
  | some ops =>
    simp only [decode, Option.map_some, Option.getD_some] at safe
    have finished : runOps ops start = out := by simpa only [runRange, decode, Option.map_some, Option.some.injEq] using ran
    exact finished ▸ key_pointer_ops ops start safe

theorem key_range_pointers {start out : CPU} {off count : Nat}
    (safe : ((decodeRange key off count).map fun code => code.all key_pointer_safe).getD false = true)
    (ran : runRange key off count start = some out) : PreservesPointers start out :=
  range_pointers safe ran

private theorem key_word_pointers {s out : CPU} (ran : runWordCycle key 0x54 s = some out) :
    PreservesPointers s out := by
  have first : ∃ ops, decodeRange key 0x54 2 = some ops := by
    exact ⟨_, rfl⟩
  obtain ⟨first, actual⟩ := first
  have firstSafe : first.all key_pointer_safe = true := by
    have h : ((decodeRange key 0x54 2).map fun code => code.all key_pointer_safe).getD false = true := by decide +kernel
    simpa only [actual, Option.map_some, Option.getD_some] using h
  let checked := runOps first s
  have headFrame := key_pointer_ops first s firstSafe
  by_cases body : checked.pc = s.pc + 6#64
  · have suffix : runRange key 0x5a 6 checked = some out := by
      simpa only [runWordCycle, actual, Bind.bind, Option.bind, Option.bind_some, show (runOps first s).pc = s.pc + 6#64 from body,
        if_true, runRange, Option.map_eq_bind, Bind.bind, Option.bind, Function.comp_def, pure] using ran
    exact headFrame.trans (key_range_pointers (by decide +kernel) suffix)
  · have finish : checked = out := by
      simpa only [runWordCycle, actual, Bind.bind, Option.bind, Option.bind_some, show ¬(runOps first s).pc = s.pc + 6#64 from body,
        if_false, pure, Option.some.injEq] using ran
    exact finish ▸ headFrame

private theorem key_byte_pointers {s out : CPU} (ran : runByteCycle key 0x6a s = some out) :
    PreservesPointers s out := by
  have first : ∃ ops, decodeRange key 0x6a 1 = some ops := by
    exact ⟨_, rfl⟩
  obtain ⟨first, actual⟩ := first
  have firstSafe : first.all key_pointer_safe = true := by
    have h : ((decodeRange key 0x6a 1).map fun code => code.all key_pointer_safe).getD false = true := by decide +kernel
    simpa only [actual, Option.map_some, Option.getD_some] using h
  let checked := runOps first s
  have headFrame := key_pointer_ops first s firstSafe
  by_cases body : checked.pc = s.pc + 4#64
  · have suffix : runRange key 0x6e 6 checked = some out := by
      simpa only [runByteCycle, actual, Bind.bind, Option.bind, Option.bind_some, show (runOps first s).pc = s.pc + 4#64 from body,
        if_true, runRange, Option.map_eq_bind, Bind.bind, Option.bind, Function.comp_def, pure] using ran
    exact headFrame.trans (key_range_pointers (by decide +kernel) suffix)
  · have finish : checked = out := by
      simpa only [runByteCycle, actual, Bind.bind, Option.bind, Option.bind_some, show ¬(runOps first s).pc = s.pc + 4#64 from body,
        if_false, pure, Option.some.injEq] using ran
    exact finish ▸ headFrame

private theorem key_word_cycles_pointers {s out : CPU} (n : Nat) (ran : wordCycles .key s n = some out) :
    PreservesPointers s out := by
  induction n generalizing out with
  | zero => simp only [wordCycles, Option.some.injEq] at ran; subst out; exact fun _ _ => rfl
  | succ n ih =>
    cases previous : wordCycles .key s n with
    | none => simp [wordCycles, previous] at ran
    | some mid =>
      have next : runWordCycle key 0x54 mid = some out := by simpa only [wordCycles, previous, Option.bind_some] using ran
      exact (ih previous).trans (key_word_pointers next)

private theorem key_byte_cycles_pointers {s out : CPU} (n : Nat) (ran : byteCycles .key s n = some out) :
    PreservesPointers s out := by
  induction n generalizing out with
  | zero => simp only [byteCycles, Option.some.injEq] at ran; subst out; exact fun _ _ => rfl
  | succ n ih =>
    cases previous : byteCycles .key s n with
    | none => simp [byteCycles, previous] at ran
    | some mid =>
      have next : runByteCycle key 0x6a mid = some out := by simpa only [byteCycles, previous, Option.bind_some] using ran
      exact (ih previous).trans (key_byte_pointers next)

theorem key_copy_pointers {s tail out : CPU} {words bytes : Nat}
    (word : wordCycles .key s words = some tail) (byte : byteCycles .key tail bytes = some out) :
    PreservesPointers s out :=
  (key_word_cycles_pointers words word).trans (key_byte_cycles_pointers bytes byte)

end Crypto.HMACSHA256.RISCV64
