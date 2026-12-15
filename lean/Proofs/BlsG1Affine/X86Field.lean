import Proofs.BlsG1Affine.X86Linked
import Proofs.BlsFp2SignBit.X86StandardLinked

namespace Crypto.BlsG1Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

theorem field_power (start : Cpu) :
    (fieldFamily start).address .power = Crypto.BlsFpInverse.X86_64.Standard.powAt accelerated (inverseBase start) :=
  rfl

theorem field_inverse_address (start : Cpu) : (fieldFamily start).address .inverse = inverseBase start :=
  rfl

theorem field_product (start : Cpu) :
    (fieldFamily start).address .multiply = Crypto.BlsFpInverse.X86_64.Standard.multiplyAt accelerated (inverseBase start) :=
  rfl

theorem field_multiply_baseline {start s out : Cpu} {authority : Authority} {code : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.StandardCall.Replay ((@fieldFamily ⟨false⟩ start).address .multiply)
      authority s code events out) :
    LinkedReplay (@fieldFamily ⟨false⟩ start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := @fieldFamily ⟨false⟩ start) (r := .multiply) live fetched form seen permission ih

theorem field_multiply_adx {start s out : Cpu} {authority : Authority} {code : List Instr} {events : List Event}
    (run : Crypto.BlsFpMul.X86_64.ADX.Replay ((@fieldFamily ⟨true⟩ start).address .multiply)
      authority s code events out) :
    LinkedReplay (@fieldFamily ⟨true⟩ start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := @fieldFamily ⟨true⟩ start) (r := .multiply) live fetched form seen permission ih

private theorem field_inverse_wrapper {start s out : Cpu} {authority : Authority} {events : List Event}
    (run : Crypto.BlsFpInverse.X86_64.Standard.WrapperReplay accelerated ((fieldFamily start).address .inverse)
      authority s events out) :
    LinkedReplay (fieldFamily start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := fieldFamily start) (r := .inverse) live fetched form seen permission ih

private theorem field_power_wrapper {fast : Bool} {start s out : Cpu} {authority : Authority} {events : List Event}
    (run : Crypto.BlsFpPow.X86_64.Standard.WrapperReplay fast ((@fieldFamily ⟨fast⟩ start).address .power)
      authority s events out) :
    LinkedReplay (@fieldFamily ⟨fast⟩ start) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen permission _ ih =>
    exact .step (family := @fieldFamily ⟨fast⟩ start) (r := .power) live fetched form seen permission ih

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
private theorem field_power_path {fast : Bool} {start s out : Cpu} {authority : Authority} {events : List Event} {power : Val}
    (run : Crypto.BlsFpPow.X86_64.Standard.Native fast power authority s events out)
    (whereAt : power = Crypto.BlsFpInverse.X86_64.Standard.powAt fast (inverseBase start) := by rfl) :
    LinkedReplay (@fieldFamily ⟨fast⟩ start) authority s events out := by
  induction run with
  | done => exact .nil _
  | wrapper first _ ih =>
    have subpath := ih whereAt
    rw [whereAt] at first
    exact (field_power_wrapper (start := start) first).append subpath
  | baseline first _ ih =>
    have subpath := ih whereAt
    rw [whereAt] at first
    exact (field_multiply_baseline (start := start) first).append subpath
  | accelerated first _ ih =>
    have subpath := ih whereAt
    rw [whereAt] at first
    exact (field_multiply_adx (start := start) first).append subpath

theorem field_widen {start s out : Cpu} {authority : Authority} {scope : BorrowScope} {events : List Event}
    (run : LinkedReplay (fieldFamily start) (Crypto.BlsFp2SignBit.X86_64.StandardCall.childAuthority authority scope) s events out) :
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
theorem field_inverse_path {start s out : Cpu} {c : Crypto.BlsFpInverse.X86_64.Standard.Invocation accelerated (inverseBase start)}
    {events : List Event} (run : Crypto.BlsFpInverse.X86_64.Standard.Native c s events out) :
    LinkedReplay (fieldFamily start) c.authority s events out := by
  induction run with
  | done => exact .nil _
  | @wrapper a b _ head _ first _ ih =>
    have segment : Crypto.BlsFpInverse.X86_64.Standard.WrapperReplay accelerated ((fieldFamily start).address .inverse)
        c.authority a head b := (field_inverse_address start).symm ▸ first
    exact (field_inverse_wrapper segment).append ih
  | @power a b _ head _ first _ ih =>
    have segment : Crypto.BlsFpPow.X86_64.Standard.Native accelerated ((fieldFamily start).address .power)
        (Crypto.BlsFpInverse.X86_64.Standard.powerAuthority c) a head b := (field_power start).symm ▸ first
    exact (field_widen (field_power_path segment)).append ih

end Crypto.BlsG1Affine.X86_64
