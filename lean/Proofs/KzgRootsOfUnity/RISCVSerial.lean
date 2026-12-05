import Proofs.KzgRootsOfUnity.RISCVFinish

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU)

theorem serial {base : Addr} {s : CPU} {order : Nat} (c : Invocation base s order) :
    ∃ out, Returned base s out order := by
  obtain ⟨k, lower, upper, eq⟩ := c.validOrder
  subst order
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lower
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) upper
  obtain ⟨_, initialized⟩ := setup c lower upper
  obtain ⟨_, root⟩ := root_value c initialized
  obtain ⟨_, first⟩ := first_value c root two
  obtain ⟨_, loop⟩ := run_loop c first.loop_start (by decide) (by omega) fits
  exact finish c loop

end Crypto.Kzg.RootsOfUnity.RISCV64
