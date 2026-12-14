import Proofs.KzgCellChallenge.ARMAcceleratedEntry

set_option autoImplicit false
namespace Crypto.Kzg.CellChallenge.ARM64.Accelerated
open Crypto.Baseline Crypto.ARM64.SHA

-- Every return trace admitted at this public register tuple is identical.
-- Defined independently of the KZG result, caller trace and chosen environment.
private def Admits (base sp data dest link : Address) (len n : Nat) : Prop :=
  ∃ s t args auth events, Hash base s t args auth events ∧
    s.sp = sp ∧ s.readReg64 .x0 = data ∧ s.readReg64 .x1 = dest ∧
    s.readReg64 .lr = link ∧ args.sha.bytes.size = len ∧ events.length = n

open Classical in
noncomputable def budget (base sp data dest link : Address) (len : Nat) : Nat :=
  if h : ∃ n, Admits base sp data dest link len n then h.choose else 0

theorem count {base sp data dest link : Address} {s t : Arm64.State}
    {args : Inputs} {len : Nat}
    {auth : Authority} {events : List Event} (h : Hash base s t args auth events)
    (stack : s.sp = sp) (input : s.readReg64 .x0 = data) (output : s.readReg64 .x1 = dest)
    (ret : s.readReg64 .lr = link) (size : args.sha.bytes.size = len) : events.length = budget base sp data dest link len := by
  have existsCount : ∃ n, Admits base sp data dest link len n :=
    ⟨_, s, t, args, auth, events, h, stack, input, output, ret, size, rfl⟩
  rw [budget, dif_pos existsCount]
  obtain ⟨_, _, _, _, _, other, a, b, c, d, l, n⟩ := existsCount.choose_spec
  exact (congrArg List.length (same_trace h other (size.trans l.symm) (stack.trans a.symm) (input.trans b.symm)
    (output.trans c.symm) (ret.trans d.symm))).trans n

#print axioms count
end Crypto.Kzg.CellChallenge.ARM64.Accelerated
