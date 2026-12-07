import Proofs.Ed25519PublicKey.X86LinkedPoints

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline

theorem encodingOffsets (windows : Bool) (base : Val) :
    base + 4688#64 = imageBase windows base .pointEncode ∧
    imageBase windows base .pointEncode + 1296#64 = imageBase windows base .fieldPower ∧
    imageBase windows base .pointEncode + 1664#64 = imageBase windows base .fieldMul ∧
    imageBase windows base .pointEncode + 1520#64 = imageBase windows base .fieldFreeze ∧
    imageBase windows base .fieldPower + 368#64 = imageBase windows base .fieldMul := by
  cases windows <;> simp only [imageBase, BitVec.add_assoc] <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

attribute [local irreducible] powerSquared powerProbed powerProducted powerRound powerReturned

set_option maxRecDepth 8192 in
private theorem powerRoundLinked {windows base authority s}
    (execution : PowerRoundExecution (imageBase windows base .fieldPower) authority s) :
    LinkedPath windows base authority s (powerRound (imageBase windows base .fieldPower) s) := by
  let pow := imageBase windows base .fieldPower
  have offset := (encodingOffsets windows base).2.2.2.2
  have square : FieldPath .mul (imageBase windows base (fieldRoutine .mul)) authority
      (powerSquareEntry s) (powerSquared s) := by
    change FieldPath .mul (imageBase windows base .fieldMul) authority (powerSquareEntry s) (powerSquared s)
    rw [← offset]
    exact execution.square
  have squareArgs := LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) execution.squareArgs
  have squareCall := LinkedPath.fromCall (routine := .fieldPower) (fun _ => rfl) execution.squareCall
  have probe := LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) execution.probe
  have initial := squareArgs.trans (squareCall.trans ((FieldPath.linked .mul square).trans probe))
  have toLatch : LinkedPath windows base authority (powerProbed s) (powerBeforeLatch pow s) := by
    unfold powerBeforeLatch
    split
    next take =>
      have product : FieldPath .mul (imageBase windows base (fieldRoutine .mul)) authority
          (powerProductEntry s) (powerProducted s) := by
        change FieldPath .mul (imageBase windows base .fieldMul) authority (powerProductEntry s) (powerProducted s)
        rw [← offset]
        exact execution.product take
      exact (LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) (execution.productArgs take)).trans
        ((LinkedPath.fromCall (routine := .fieldPower) (fun _ => rfl) (execution.productCall take)).trans
          (FieldPath.linked .mul product))
    next _ => exact ⟨[], .nil _⟩
  exact initial.trans (toLatch.trans (LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) execution.latch))

set_option maxRecDepth 8192 in
theorem PowerExecution.linked {windows base authority s}
    (execution : PowerExecution (imageBase windows base .fieldPower) authority s) :
    LinkedPath windows base authority s (powerReturned (imageBase windows base .fieldPower) s) := by
  let pow := imageBase windows base .fieldPower
  have initial := LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) execution.entry
  have chain (n : Nat) (bound : n ≤ 255) : LinkedPath windows base authority s (powerPrefix pow s n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      have round := powerRoundLinked (execution.round ⟨n, by omega⟩)
      exact (ih (by omega)).trans round
  exact (chain 255 (by decide)).trans (LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) execution.ret)

set_option maxRecDepth 8192 in
private theorem encodeCalleeLinked {windows base authority s} (call : EncodeCall)
    (execution : EncodeCalleeExecution call (imageBase windows base .pointEncode) authority s) :
    LinkedPath windows base authority s (encodeCallee call (imageBase windows base .pointEncode) s) := by
  have offsets := encodingOffsets windows base
  cases call
  case power =>
    change PowerExecution (imageBase windows base .pointEncode + 1296#64) authority s at execution
    change LinkedPath windows base authority s (powerReturned (imageBase windows base .pointEncode + 1296#64) s)
    rw [offsets.2.1] at execution ⊢
    exact PowerExecution.linked execution
  case affineX | affineY =>
    change FieldPath .mul (imageBase windows base .pointEncode + 1664#64) authority s _ at execution
    rw [offsets.2.2.1] at execution
    exact FieldPath.linked .mul execution
  case freezeX | freezeY =>
    change FreezePath (imageBase windows base .pointEncode + 1520#64) authority s _ at execution
    rw [offsets.2.2.2.1] at execution
    obtain ⟨events, steps⟩ := execution
    exact ⟨events, LinkedReplay.fromFreeze (routine := .fieldFreeze) (fun _ => rfl) steps⟩

set_option maxRecDepth 8192 in
private theorem encodeCallLinked {windows base authority s} (call : EncodeCall)
    (execution : EncodeCallExecution call (imageBase windows base .pointEncode) authority s) :
    LinkedPath windows base authority s (encodeAfter call (imageBase windows base .pointEncode) s) :=
  (LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) execution.args).trans
    ((LinkedPath.fromCall (routine := .pointEncode) (fun _ => rfl) execution.direct).trans
      (encodeCalleeLinked call execution.callee))

attribute [local irreducible] encodeAfter encodeReturned

set_option maxRecDepth 8192 in
theorem EncodeExecution.linked {windows base authority s}
    (native : EncodeExecution (base + 4688#64) authority s) :
    LinkedPath windows base authority s (encodeReturned (base + 4688#64) s) := by
  have position := (encodingOffsets windows base).1
  rw [position] at native ⊢
  have start := LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) native.save
  have power := encodeCallLinked .power native.power
  have affineX := encodeCallLinked .affineX native.affineX
  have affineY := encodeCallLinked .affineY native.affineY
  have freezeX := encodeCallLinked .freezeX native.freezeX
  have freezeY := encodeCallLinked .freezeY native.freezeY
  have finish := LinkedPath.fromScalar (routine := .pointEncode) (fun _ => rfl) native.ret
  exact start.trans (power.trans (affineX.trans (affineY.trans (freezeX.trans (freezeY.trans finish)))))

end Crypto.Ed25519.PublicKey.X86_64
