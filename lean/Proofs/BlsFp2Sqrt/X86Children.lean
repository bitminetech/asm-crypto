import Proofs.BlsFp2Sqrt.X86Public

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.X86_64 (InverseInvocation InverseNative)

theorem lift_multiply {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.Replay (codeBase base .multiply) authority s code events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .multiply) live fetch (.mul (.multiply form)) seen grants ih

theorem lift_add {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay (codeBytes .addition) (codeBase base .addition) authority s code events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .addition) live fetch (.add (.add form)) seen grants ih

theorem lift_inverse_wrapper {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpInverse.X86_64.WrapperReplay (inverseAt base) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .inverse) live fetch (.inv (.inverse form)) seen grants ih

theorem lift_power_wrapper {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.WrapperReplay (codeBase base .power) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .power) live fetch (.pow (.power form)) seen grants ih

theorem lift_power {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Native (codeBase base .power) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | done => exact .nil _
  | wrapper first _ ih => exact (lift_power_wrapper first).append ih
  | product first _ ih =>
    have delta : Crypto.BlsFpPow.X86_64.calleeBase (codeBase base .power) = codeBase base .multiply :=
      power_product base
    rw [delta] at first
    exact (lift_multiply first).append ih

theorem lift_authority {base : Val} {authority : Authority} {scope : BorrowScope}
    {s out : Cpu} {events : List Event}
    (path : LinkedReplay (family base) (Crypto.BlsFp2SignBit.X86_64.childAuthority authority scope) s events out) :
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

theorem lift_inverse {base : Val} {c : InverseInvocation (inverseAt base)} {s out : Cpu}
    {events : List Event} (path : InverseNative c s events out) :
    LinkedReplay (family base) c.authority s events out := by
  induction path with
  | done => exact .nil _
  | wrapper first _ ih => exact (lift_inverse_wrapper first).append ih
  | power first _ ih =>
    rw [inverse_power] at first
    exact (lift_authority (lift_power first)).append ih

end Crypto.BlsFp2Sqrt.X86_64
