import Proofs.BlsFp2Sqrt.X86Linked
import Proofs.Poly1305.X86Fragments

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.Poly1305.X86_64 (scalarShape)

private def formChecked (i : Instr) : Bool :=
  match i.op with
  | .setcc .e (.reg _ false) => true
  | .bin .test .b (.reg _ false) (.reg _ false) => true
  | .cmov .e .q _ (.reg _ false) => true
  | .call (.rel _) => i.len == 5
  | .un .dec _ _ => true
  | op => (scalarShape op).isSome

set_option maxRecDepth 20000 in
private theorem wrapper_forms_checked : code.all formChecked = true := by
  cases build with | mk adx => cases adx <;> decide +kernel

theorem wrapper_form {i : Instr} (member : i ∈ code) : Form .wrapper i := by
  have checked := List.all_eq_true.mp wrapper_forms_checked i member
  obtain ⟨op, n⟩ := i
  change formChecked ⟨op,n⟩ = true at checked
  unfold formChecked at checked
  split at checked
  · rename_i reg equal
    change op = _ at equal
    subst op
    exact .setEqual reg n
  · rename_i l r equal
    change op = _ at equal
    subst op
    exact .testByte l r n
  · rename_i d r equal
    change op = _ at equal
    subst op
    exact .selectEqual d r n
  · rename_i d equal
    change op = _ at equal
    subst op
    have len : n = 5 := of_decide_eq_true checked
    subst n
    exact .ordinary (.directCall d rfl) (by intro r h; cases h) (by intro l r h; cases h)
  · rename_i width dst equal
    change op = _ at equal
    subst op
    exact .ordinary (.localInstruction (.scalar ⟨.count false width dst, rfl⟩))
      (by intro r h; cases h) (by intro l r h; cases h)
  · rename_i noSet noTest noSelect noCall noDec
    obtain ⟨⟨shape, eq⟩, _⟩ := Option.isSome_iff_exists.mp checked
    exact .ordinary (.localInstruction (.scalar ⟨shape, eq⟩))
      (fun r h => noSet r h) (fun l r h => noTest l r h)

end Crypto.BlsFp2Sqrt.X86_64
