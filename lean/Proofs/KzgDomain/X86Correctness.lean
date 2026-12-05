import Proofs.KzgDomain.X86Safety

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86
open Crypto.KzgBitReversal.X86_64 (invocationCode scanCode visitCode advance)

private theorem visit_bound (i : Crypto.KzgBitReversal.Index 12) :
    (visitCode 32 i ++ advance).length ≤ 512 := by
  unfold visitCode
  split <;> decide +kernel

private theorem scan_bound (n i : Nat) : (scanCode 12 32 n i).length ≤ n * 512 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scanCode]
    split
    · rename_i fit
      have next := ih (i + 1)
      have visit := visit_bound ⟨i, fit⟩
      simp only [List.length_append] at visit ⊢
      rw [Nat.succ_mul]
      omega
    · exact Nat.zero_le _

private theorem reverse_bound : (invocationCode 12 32).length ≤ reversalBound := by
  unfold invocationCode reversalBound
  rw [if_neg (by decide : (32 : Nat) ≠ 0)]
  simp only [List.length_append]
  have scan := scan_bound (2 ^ 12) 0
  have fixed : Crypto.KzgBitReversal.X86_64.entry.length + Crypto.KzgBitReversal.X86_64.setup.length +
      Crypto.KzgBitReversal.X86_64.exit.length ≤ 64 := by decide +kernel
  omega

attribute [local irreducible] invocationCode

private theorem observation_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]

private theorem enter_count (a b : Val) : (enterTrace a b).length = (enterTrace 0 0).length := rfl
private theorem second_count (a b : Val) : (reversalTrace a b).length = (reversalTrace 0 0).length := rfl

private theorem total_bound {first roots prep bit finish : List Crypto.X86_64.Event}
    {firstN rootsN prepN bitN finishN : Nat}
    (a : first.length = firstN) (b : roots.length ≤ rootsN) (c : prep.length = prepN)
    (d : bit.length ≤ bitN) (e : finish.length = finishN) :
    ((((first ++ roots) ++ prep) ++ bit) ++ finish).length ≤ firstN + rootsN + prepN + bitN + finishN := by
  simp only [List.length_append, a, c, e]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left b _) _) d) _

theorem Invocation.executable {base : Val} (c : Call base) (env : Environment c.ready) :
    ∃ trace out, Scheduled c env trace out ∧ trace.length ≤ stepBound := by
  obtain ⟨before, m, first⟩ := c.ready.first_call env
  obtain ⟨mid, roots, root, bound⟩ := c.ready.run_roots env before.length m first.cells
  obtain ⟨prepare, entry, second⟩ := first.run_second root
  obtain ⟨reverse, done, bit⟩ := c.ready.run_reversal second.ready env (before.length + roots.length + prepare.length)
  obtain ⟨finish, out, last⟩ := first.run_finish root second bit
  have scheduled : Scheduled c env ((((before ++ roots) ++ prepare) ++ reverse) ++ finish) out :=
    .phases first root second bit last
  have firstSteps := (congrArg List.length first.tracePublic).trans (enter_count _ _)
  have prepSteps := (congrArg List.length second.observe).trans (second_count _ _)
  have finalSteps := (congrArg List.length last.nativeTrace).trans (observation_length _ _)
  have total := total_bound firstSteps bound prepSteps (bit.bound.trans reverse_bound) finalSteps
  exact ⟨_, out, scheduled, total⟩

end Crypto.Kzg.Domain.X86_64
