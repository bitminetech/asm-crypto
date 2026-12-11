import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Baseline.BorrowedState

open Crypto.HMACSHA256 (BorrowedNative)

/-- Baseline for an always-successful state transition in exclusively borrowed
caller storage. Native result specifications describe the state update and ABI.
The status register of each completed result must agree with the reference. -/
structure Requirements where
  native : BorrowedNative
  status : native.State → BitVec 64
  referenceStatus : {base : Address} → native.Call base → BitVec 64

structure Equal (requirements : Requirements) : Prop where
  leaf : Stateless.Equal requirements.native.requirements
  status : ∀ {base : Address} (call : requirements.native.Call base) out,
    requirements.native.result call out →
    requirements.status out = requirements.referenceStatus call

theorem Equal.noFailure {requirements : Requirements} (proof : Equal requirements)
    (success : ∀ {base : Address} (call : requirements.native.Call base),
      requirements.referenceStatus call = 0)
    {base : Address} {call : requirements.native.Call base} {out}
    (complete : requirements.native.result call out) :
    requirements.status out = 0 := (proof.status call out complete).trans (success call)

end Crypto.Baseline.BorrowedState
