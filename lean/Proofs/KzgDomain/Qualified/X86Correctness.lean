import Proofs.KzgDomain.Qualified.X86Safety

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.X86_64

open X86
private theorem observation_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, Crypto.HMACSHA256.X86_64.rangeEvents, List.length_cons, ih]

private theorem enter_count (a b : Val) : (enterTrace a b).length = (enterTrace 0 0).length := rfl
private theorem second_count (profile : Profile) (a b : Val) : (reversalTrace profile a b).length = (reversalTrace profile 0 0).length := rfl

private theorem total_bound {first roots prep bit finish : List Crypto.X86_64.Event}
    {firstN rootsN prepN bitN finishN : Nat}
    (a : first.length = firstN) (b : roots.length ≤ rootsN) (c : prep.length = prepN)
    (d : bit.length ≤ bitN) (e : finish.length = finishN) :
    ((((first ++ roots) ++ prep) ++ bit) ++ finish).length ≤ firstN + rootsN + prepN + bitN + finishN := by
  simp only [List.length_append, a, c, e]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left b _) _) d) _

theorem Invocation.executable {profile : Profile} {base : Val} (c : Call profile base) (env : Environment c.ready) :
    ∃ trace out, Scheduled c env trace out ∧ trace.length ≤ stepBound profile := by
  obtain ⟨before, m, first⟩ := c.ready.first_call env
  obtain ⟨mid, roots, root, bound⟩ := c.ready.run_roots env before.length m first.cells
  obtain ⟨prepare, entry, second⟩ := first.run_second root
  obtain ⟨reverse, done, bit⟩ := c.ready.run_reversal second.ready env (before.length + roots.length + prepare.length)
  obtain ⟨finish, out, last⟩ := first.run_finish root second bit
  have scheduled : Scheduled c env ((((before ++ roots) ++ prepare) ++ reverse) ++ finish) out :=
    .phases first root second bit last
  have firstSteps := (congrArg List.length first.tracePublic).trans (enter_count _ _)
  have prepSteps := (congrArg List.length second.observe).trans (second_count _ _ _)
  have finalSteps := (congrArg List.length last.nativeTrace).trans (observation_length _ _)
  have total := total_bound firstSteps bound prepSteps bit.bound finalSteps
  exact ⟨_, out, scheduled, total⟩

end Crypto.Kzg.Domain.Qualified.X86_64
