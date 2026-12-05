import Proofs.BlsFpPow.ARMPrecompute

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 14000 in
theorem fill_table {base : Word} (c : Invocation base) (s : State) (left : Nat) (fits : left ≤ 14)
    (known : TableAt c s (16 - left))
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (multiply : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ TableAt c out 16 := by
  induction left generalizing s with
  | zero => exact ⟨s, [], .nil _ known.frame.active, known⟩
  | succ left ih =>
    let i : Fin 16 := ⟨16 - (left + 1), by omega⟩
    obtain ⟨mid, early, first, next⟩ := precompute_step c i (by change 2 ≤ 16 - (left + 1); omega)
      known wrapper multiply
    have count : i.val + 1 = 16 - left := by change 16 - (left + 1) + 1 = _; omega
    rw [count] at next
    obtain ⟨out, later, rest, done⟩ := ih mid (by omega) next (first.keeps_code wrapper) (first.keeps_code multiply)
    exact ⟨out, early ++ later, first.append rest, done⟩

theorem precomputed {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ TableAt c out 16 := by
  obtain ⟨s, early, initialPath, initial⟩ := begin_precompute c
  obtain ⟨out, tail, rest, done⟩ := fill_table c s 14 (by decide) initial
    (initialPath.keeps_code c.wrapperLoaded) (initialPath.keeps_code c.productLoaded)
  exact ⟨out, early ++ tail, initialPath.append rest, done⟩

end Crypto.BlsFpPow.ARM64
