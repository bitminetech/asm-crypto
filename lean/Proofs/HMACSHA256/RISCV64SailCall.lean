import Proofs.HMACSHA256.RISCV64SymbolicEqual
import Proofs.HMACSHA256.RISCV64SailScheduling

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 12000

/-- A paired legacy timing proof with the ownership of its selected trace. -/
def OwnedTiming (legacy : BorrowedNative) : Prop :=
  ∀ {base : Addr} (a b : legacy.Call base) (envA : legacy.Environment a) (envB : legacy.Environment b),
    legacy.samePublic a b → ∀ profile : legacy.Profile base,
      ∃ outA outB events cost,
        legacy.costed a envA profile events outA cost ∧ legacy.costed b envB profile events outB cost ∧
        (∀ event ∈ events, ∀ access ∈ legacy.accesses event, CallAccess (legacy.scope a) access) ∧
        (∀ event ∈ events, ∀ access ∈ legacy.accesses event, CallAccess (legacy.scope b) access)

/-- Transfer an invocation whose selected legacy paths provide ownership of
all data accesses. The remaining inputs are machine and linker facts. -/
structure PlacedSailTransfer (legacy : BorrowedNative) where
  Environment : {base : Addr} → legacy.Call base → Type
  lower : ∀ {base : Addr} {call : legacy.Call base}, Environment call → legacy.Environment call
  execution : ∀ {base : Addr} {call : legacy.Call base}, Environment call →
    List legacy.Event → legacy.State → Machine → Prop
  realize : ∀ {base : Addr} {call : legacy.Call base} (env : Environment call) {events out},
    legacy.scheduled call (lower env) events out →
    (∀ event ∈ events, ∀ access ∈ legacy.accesses event, CallAccess (legacy.scope call) access) →
    ∃ actual, execution env events out actual

def PlacedSailTransfer.specification {legacy : BorrowedNative} (lift : PlacedSailTransfer legacy) :
    BorrowedNative where
  State := legacy.State × Machine
  Event := legacy.Event
  Call := legacy.Call
  Environment := lift.Environment
  Profile := legacy.Profile
  scope c := legacy.scope c
  accesses e := legacy.accesses e
  environmentAccess env tick state := legacy.environmentAccess (lift.lower env) tick state.1
  permittedEnvironment env tick state := legacy.permittedEnvironment (lift.lower env) tick state.1
  result c state := legacy.result c state.1
  stepBound c := legacy.stepBound c
  scheduled c env events state :=
    legacy.scheduled c (lift.lower env) events state.1 ∧ lift.execution env events state.1 state.2
  costed c env profile events state cost :=
    legacy.costed c (lift.lower env) profile events state.1 cost ∧ lift.execution env events state.1 state.2
  samePublic a b := legacy.samePublic a b

theorem PlacedSailTransfer.equal {legacy : BorrowedNative} (lift : PlacedSailTransfer legacy)
    (complete : legacy.Complete) (timing : OwnedTiming legacy) (units : ∀ base, legacy.Profile base)
    (erase : ∀ {base : Addr} {call : legacy.Call base} {env profile events out cost},
      legacy.costed call env profile events out cost → legacy.scheduled call env events out) :
    Stateless.Equal lift.specification.requirements := by
  refine BorrowedNative.equal lift.specification ?_ ?_ units ?_
  · intro base call env
    obtain ⟨out, events, old, bound, result, safety⟩ := complete call (lift.lower env)
    obtain ⟨sail, actual⟩ := lift.realize env old safety
    exact ⟨(out, sail), events, ⟨old, actual⟩, bound, result, safety⟩
  · intro base a b envA envB same profile
    obtain ⟨left, right, events, cost, timeA, timeB, ownedA, ownedB⟩ :=
      timing a b (lift.lower envA) (lift.lower envB) same profile
    obtain ⟨sailA, runA⟩ := lift.realize envA (erase timeA) ownedA
    obtain ⟨sailB, runB⟩ := lift.realize envB (erase timeB) ownedB
    exact ⟨(left, sailA), (right, sailB), events, cost, ⟨timeA, runA⟩, ⟨timeB, runB⟩⟩
  · intro base call env profile events state cost timed
    exact ⟨erase timed.1, timed.2⟩


/-- Transfer a scheduled invocation using a complete Sail replay for the chosen environment. -/
structure SailTransfer (legacy : BorrowedNative) where
  Environment : {base : Addr} → legacy.Call base → Type
  lower : ∀ {base : Addr} {call : legacy.Call base}, Environment call → legacy.Environment call
  execution : ∀ {base : Addr} {call : legacy.Call base}, Environment call →
    List legacy.Event → legacy.State → Machine → Prop
  realize : ∀ {base : Addr} {call : legacy.Call base} (env : Environment call) {events out},
    legacy.scheduled call (lower env) events out → ∃ actual, execution env events out actual

def SailTransfer.specification {legacy : BorrowedNative} (lift : SailTransfer legacy) :
    BorrowedNative where
  State := legacy.State × Machine
  Event := legacy.Event
  Call := legacy.Call
  Environment := lift.Environment
  Profile := legacy.Profile
  scope c := legacy.scope c
  accesses e := legacy.accesses e
  environmentAccess env tick state := legacy.environmentAccess (lift.lower env) tick state.1
  permittedEnvironment env tick state := legacy.permittedEnvironment (lift.lower env) tick state.1
  result c state := legacy.result c state.1
  stepBound c := legacy.stepBound c
  scheduled c env events state :=
    legacy.scheduled c (lift.lower env) events state.1 ∧ lift.execution env events state.1 state.2
  costed c env profile events state cost :=
    legacy.costed c (lift.lower env) profile events state.1 cost ∧ lift.execution env events state.1 state.2
  samePublic a b := legacy.samePublic a b

theorem SailTransfer.equal {legacy : BorrowedNative} (lift : SailTransfer legacy)
    (equal : Stateless.Equal legacy.requirements) (units : ∀ base, legacy.Profile base)
    (erase : ∀ {base : Addr} {call : legacy.Call base} {env profile events out cost},
      legacy.costed call env profile events out cost → legacy.scheduled call env events out) :
    Stateless.Equal lift.specification.requirements := by
  refine BorrowedNative.equal lift.specification ?_ ?_ units ?_
  · intro base call env
    obtain ⟨out, events, old, bound, result, safety⟩ :=
      equal.referenceAndSafety call (lift.lower env)
    obtain ⟨sail, actual⟩ := lift.realize env old
    exact ⟨(out, sail), events, ⟨old, actual⟩, bound, result, safety⟩
  · intro base a b envA envB same profile
    obtain ⟨left, right, events, cost, timeA, timeB⟩ :=
      equal.instructionTiming a b (lift.lower envA) (lift.lower envB) same profile
    obtain ⟨sailA, runA⟩ := lift.realize envA (erase timeA)
    obtain ⟨sailB, runB⟩ := lift.realize envB (erase timeB)
    exact ⟨(left, sailA), (right, sailB), events, cost, ⟨timeA, runA⟩, ⟨timeB, runB⟩⟩
  · intro base call env profile events state cost timed
    exact ⟨erase timed.1, timed.2⟩


end Crypto.HMACSHA256.RISCV64
