import Proofs.Ed25519PublicKey.LinkedScope

namespace Crypto.Ed25519.PublicKey

def callPush : LinkedProfile → Nat
  | .x86Unix | .x86Windows => 8
  | .armUnix | .armWindows | .rvLinux => 0

def routineFrame : LinkedProfile → LinkedRoutine → Nat
  | .x86Unix, r | .x86Windows, r => match r with
    | .publicKey => 248 | .expand => 120 | .pointMul => 440 | .pointAdd => 632 | .pointDouble => 440
    | .pointEncode => 152 | .fieldPower => 120 | .fieldMul => 72
    | .sha512 => 264 | .shaUpdate | .shaFinal => 56 | .shaBlocks => 696
    | .fieldFreeze | .fieldAdd | .fieldSub | .shaInit => 0
  | .armUnix, r | .armWindows, r => match r with
    | .publicKey => 288 | .expand => 160 | .pointMul => 480 | .pointAdd => 672 | .pointDouble => 480
    | .pointEncode => 192 | .fieldPower => 160 | .fieldMul => 64
    | .sha512 => 304 | .shaUpdate | .shaFinal => 96 | .shaBlocks => 640
    | .fieldFreeze | .fieldAdd | .fieldSub | .shaInit => 0
  | .rvLinux, r => match r with
    | .publicKey => 304 | .expand => 176 | .pointMul => 496 | .pointAdd => 688 | .pointDouble => 496
    | .pointEncode => 208 | .fieldPower => 176 | .fieldMul => 64
    | .sha512 => 320 | .shaUpdate | .shaFinal => 112 | .shaBlocks => 752
    | .fieldFreeze | .fieldAdd | .fieldSub | .shaInit => 0

def directCallees : LinkedRoutine → List LinkedRoutine
  | .publicKey => [.expand, .pointMul, .pointEncode]
  | .expand => [.sha512]
  | .pointMul => [.pointAdd, .pointDouble]
  | .pointAdd | .pointDouble => [.fieldAdd, .fieldSub, .fieldMul]
  | .pointEncode => [.fieldPower, .fieldMul, .fieldFreeze]
  | .fieldPower => [.fieldMul]
  | .sha512 => [.shaInit, .shaUpdate, .shaFinal]
  | .shaUpdate | .shaFinal => [.shaBlocks]
  | .fieldFreeze | .fieldMul | .fieldAdd | .fieldSub | .shaInit | .shaBlocks => []

def linkedStackBudget (profile : LinkedProfile) (r : LinkedRoutine) : Nat :=
  let own := routineFrame profile r
  let next := fun depth => callPush profile + depth
  let field := routineFrame profile .fieldMul
  let blocks := routineFrame profile .shaBlocks
  let hash := routineFrame profile .sha512 +
    next (max (routineFrame profile .shaUpdate) (routineFrame profile .shaFinal) + next blocks)
  let expand := routineFrame profile .expand + next hash
  let point := routineFrame profile .pointMul +
    next (max (routineFrame profile .pointAdd) (routineFrame profile .pointDouble) + next field)
  let power := routineFrame profile .fieldPower + next field
  let encode := routineFrame profile .pointEncode + next power
  match r with
  | .publicKey => own + next (max expand (max point encode))
  | .expand => expand
  | .pointMul => point
  | .pointAdd | .pointDouble => own + next field
  | .pointEncode => encode
  | .fieldPower => power
  | .sha512 => hash
  | .shaUpdate | .shaFinal => own + next blocks
  | .fieldFreeze | .fieldMul | .fieldAdd | .fieldSub | .shaInit | .shaBlocks => own

inductive CallDepth (profile : LinkedProfile) : LinkedRoutine → Nat → Prop where
  | current (r : LinkedRoutine) : CallDepth profile r (routineFrame profile r)
  | nested {caller callee depth} : callee ∈ directCallees caller → CallDepth profile callee depth →
    CallDepth profile caller (routineFrame profile caller + callPush profile + depth)

private theorem linkedStack_leaf (profile : LinkedProfile) (r : LinkedRoutine) :
    routineFrame profile r ≤ linkedStackBudget profile r := by
  cases profile <;> cases r <;> decide +kernel

private theorem linkedStack_edge (profile : LinkedProfile) (caller callee : LinkedRoutine)
    (called : callee ∈ directCallees caller) :
    routineFrame profile caller + callPush profile + linkedStackBudget profile callee ≤
      linkedStackBudget profile caller := by
  cases profile <;> cases caller <;> cases callee <;>
    first | exact (show False from by simpa [directCallees] using called).elim | decide +kernel

theorem CallDepth.bounded {profile r n} (path : CallDepth profile r n) :
    n ≤ linkedStackBudget profile r := by
  induction path with
  | current r => exact linkedStack_leaf profile r
  | nested called _ ih => exact (Nat.add_le_add_left ih _).trans (linkedStack_edge profile _ _ called)

theorem publicKeyStackDepth {profile n} (path : CallDepth profile .publicKey n) :
    n ≤ privateStackBytes profile := by
  have budget : linkedStackBudget profile .publicKey = privateStackBytes profile := by cases profile <;> rfl
  exact budget ▸ path.bounded

end Crypto.Ed25519.PublicKey
