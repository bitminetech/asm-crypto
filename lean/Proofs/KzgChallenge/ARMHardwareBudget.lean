import Proofs.KzgChallenge.ARMAcceleratedEntry

set_option autoImplicit false
namespace Crypto.Kzg.Challenge.ARM64.Accelerated
open Crypto.Baseline Crypto.ARM64.SHA

-- Every return trace admitted at this public register tuple is identical.
-- Defined independently of the KZG result, caller trace and chosen environment.
private def Admits (base sp data link : Address) (n : Nat) : Prop :=
  ∃ s t blob comm auth events, Hash base s t blob comm auth events ∧
    s.sp = sp ∧ s.readReg64 .x0 = data ∧ s.readReg64 .x1 = data + 131200#64 ∧
    s.readReg64 .lr = link ∧ events.length = n

open Classical in
noncomputable def budget (base sp data link : Address) : Nat :=
  if h : ∃ n, Admits base sp data link n then h.choose else 0

theorem count {base sp data link : Address} {s t : Arm64.State}
    {blob : EthLib.Cryptography.Kzg.Blob} {comm : EthLib.Cryptography.Kzg.Bytes48}
    {auth : Authority} {events : List Event} (h : Hash base s t blob comm auth events)
    (stack : s.sp = sp) (input : s.readReg64 .x0 = data) (output : s.readReg64 .x1 = data + 131200#64)
    (ret : s.readReg64 .lr = link) : events.length = budget base sp data link := by
  have existsCount : ∃ n, Admits base sp data link n :=
    ⟨_, s, t, blob, comm, auth, events, h, stack, input, output, ret, rfl⟩
  rw [budget, dif_pos existsCount]
  obtain ⟨_, _, _, _, _, _, other, a, b, c, d, n⟩ := existsCount.choose_spec
  exact (congrArg List.length (same_trace h other (stack.trans a.symm) (input.trans b.symm)
    (output.trans c.symm) (ret.trans d.symm))).trans n

#print axioms count
end Crypto.Kzg.Challenge.ARM64.Accelerated
