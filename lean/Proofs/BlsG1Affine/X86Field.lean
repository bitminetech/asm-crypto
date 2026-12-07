import Proofs.BlsG1Affine.X86Linked

namespace Crypto.BlsG1Affine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

theorem field_power (start : Cpu) :
    (fieldFamily start).address .power = Crypto.BlsFpInverse.X86_64.powAt (inverseBase start) := by
  change Crypto.BlsFpInverse.X86_64.powAt (Crypto.BlsFp2Inverse.X86_64.inverseAt (fieldAnchor start)) = _
  rw [field_inverse]

theorem field_inverse_address (start : Cpu) : (fieldFamily start).address .inverse = inverseBase start :=
  field_inverse start

theorem field_product (start : Cpu) :
    (fieldFamily start).address .multiply = Crypto.BlsFpInverse.X86_64.multiplyAt (inverseBase start) := by
  change fieldAnchor start + BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86MulDelta = _
  rw [← Crypto.BlsFp2Inverse.X86_64.nested_product_address, field_inverse]

theorem field_multiply_path {start s out : Cpu} {authority : Authority} {code : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.Replay ((fieldFamily start).address .multiply) authority s code events out) :
    LinkedReplay (fieldFamily start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := fieldFamily start) (r := .multiply) live fetched (.multiply form) seen permission ih

private theorem field_inverse_wrapper {start s out : Cpu} {authority : Authority} {events : List Event}
    (run : Crypto.BlsFpInverse.X86_64.WrapperReplay ((fieldFamily start).address .inverse) authority s events out) :
    LinkedReplay (fieldFamily start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := fieldFamily start) (r := .inverse) live fetched (.inverse form) seen permission ih

private theorem field_power_wrapper {start s out : Cpu} {authority : Authority} {events : List Event}
    (run : Crypto.BlsFpPow.X86_64.WrapperReplay ((fieldFamily start).address .power) authority s events out) :
    LinkedReplay (fieldFamily start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := fieldFamily start) (r := .power) live fetched (.power form) seen permission ih

private theorem field_power_path {start s out : Cpu} {authority : Authority} {events : List Event}
    (run : Crypto.BlsFpPow.X86_64.Native ((fieldFamily start).address .power) authority s events out) :
    LinkedReplay (fieldFamily start) authority s events out := by
  induction run with
  | done => exact .nil _
  | wrapper first _ ih => exact ((field_power_wrapper (start := start)) first).append ih
  | product first _ ih =>
    rw [field_power, Crypto.BlsFpInverse.X86_64.product_base, ← field_product] at first
    exact ((field_multiply_path (start := start)) first).append ih

theorem field_widen {start s out : Cpu} {authority : Authority} {scope : BorrowScope} {events : List Event}
    (run : LinkedReplay (fieldFamily start) (Crypto.BlsFp2SignBit.X86_64.childAuthority authority scope) s events out) :
    LinkedReplay (fieldFamily start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | @step s t image instr events data live fetched form seen grants _ ih =>
    refine .step (family := fieldFamily start) (r := image) live fetched form seen ?_ ih
    refine ⟨fun p allowed => ⟨(grants.1 p allowed).1, (grants.1 p allowed).2.1⟩, ?_⟩
    intro action found p bytes
    obtain ⟨canon, permit⟩ := grants.2 action found p bytes
    refine ⟨canon, ?_⟩
    cases writing : action.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at permit ⊢
    all_goals exact permit.1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem field_inverse_path {start s out : Cpu} {c : Crypto.BlsFpInverse.X86_64.Invocation (inverseBase start)}
    {events : List Event} (run : Crypto.BlsFpInverse.X86_64.Native c s events out) :
    LinkedReplay (fieldFamily start) c.authority s events out := by
  induction run with
  | done => exact .nil _
  | @wrapper a b _ head _ first _ ih =>
    have segment : Crypto.BlsFpInverse.X86_64.WrapperReplay ((fieldFamily start).address .inverse)
        c.authority a head b := (field_inverse_address start).symm ▸ first
    exact (field_inverse_wrapper segment).append ih
  | @power a b _ head _ first _ ih =>
    have segment : Crypto.BlsFpPow.X86_64.Native ((fieldFamily start).address .power)
        (Crypto.BlsFpInverse.X86_64.powerAuthority c) a head b := (field_power start).symm ▸ first
    exact (field_widen (field_power_path segment)).append ih

end Crypto.BlsG1Affine.X86_64
