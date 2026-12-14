import Proofs.BlsFp2Sqrt.X86Public

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.X86_64 (InverseInvocation InverseNative)

theorem lift_multiply {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.StandardCall.Replay (@codeBase ⟨false⟩ base .multiply) authority s code events out) :
    LinkedReplay (@family ⟨false⟩ base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := @family ⟨false⟩ base) (r := .multiply) live fetch (@Form.mul ⟨false⟩ _ (.multiply rfl form)) seen grants ih

theorem lift_adx {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.ADX.Replay (@codeBase ⟨true⟩ base .multiply) authority s code events out) :
    LinkedReplay (@family ⟨true⟩ base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := @family ⟨true⟩ base) (r := .multiply) live fetch (@Form.mul ⟨true⟩ _ (.adx rfl form)) seen grants ih

theorem lift_add {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay (codeBytes .addition) (codeBase base .addition) authority s code events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .addition) live fetch (.add (.add form)) seen grants ih

theorem lift_inverse_wrapper {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpInverse.X86_64.Standard.WrapperReplay build.adx (inverseAt base) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .inverse) live fetch (.inv (.inverse form)) seen grants ih

theorem lift_power_wrapper {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Standard.WrapperReplay build.adx (codeBase base .power) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .power) live fetch (.pow (.power form)) seen grants ih

private theorem power_lift_for (fast : Bool) {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Standard.Native fast (@codeBase ⟨fast⟩ base .power) authority s events out) :
    LinkedReplay (@family ⟨fast⟩ base) authority s events out := by
  generalize h : @codeBase ⟨fast⟩ base .power = child at path
  induction path with
  | done => exact .nil _
  | wrapper first _ ih =>
    rw [← h] at first
    exact (@lift_power_wrapper ⟨_⟩ base _ _ _ _ first).append (ih h)
  | baseline first _ ih =>
    rw [← h] at first
    have delta : Crypto.BlsFpPow.X86_64.Standard.calleeBase false (@codeBase ⟨false⟩ base .power) =
        @codeBase ⟨false⟩ base .multiply := @power_product ⟨false⟩ base
    rw [delta] at first
    exact (lift_multiply first).append (ih h)
  | accelerated first _ ih =>
    rw [← h] at first
    have delta : Crypto.BlsFpPow.X86_64.Standard.calleeBase true (@codeBase ⟨true⟩ base .power) =
        @codeBase ⟨true⟩ base .multiply := @power_product ⟨true⟩ base
    rw [delta] at first
    exact (lift_adx first).append (ih h)

theorem lift_power {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Standard.Native build.adx (codeBase base .power) authority s events out) :
    LinkedReplay (family base) authority s events out :=
  power_lift_for build.adx (base := base) path

theorem lift_authority {base : Val} {authority : Authority} {scope : BorrowScope}
    {s out : Cpu} {events : List Event}
    (path : LinkedReplay (family base) (Crypto.BlsFp2Inverse.X86_64.childAuthority authority scope) s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | @step s t image instr events data live fetch form seen grants rest ih =>
    refine .step (family := family base) (r := image) live fetch form seen ?_ ih
    refine ⟨fun p h => ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩, ?_⟩
    intro action found p bytes
    obtain ⟨canon, permit⟩ := grants.2 action found p bytes
    refine ⟨canon, ?_⟩
    cases writing : action.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at permit ⊢
    all_goals exact permit.1

theorem lift_inverse {base : Val} {c : InverseInvocation build.adx (inverseAt base)} {s out : Cpu}
    {events : List Event} (path : InverseNative c s events out) :
    LinkedReplay (family base) c.authority s events out := by
  induction path with
  | done => exact .nil _
  | wrapper first _ ih => exact (lift_inverse_wrapper first).append ih
  | power first _ ih =>
    rw [inverse_power] at first
    exact (lift_authority (lift_power first)).append ih

end Crypto.BlsFp2Sqrt.X86_64
