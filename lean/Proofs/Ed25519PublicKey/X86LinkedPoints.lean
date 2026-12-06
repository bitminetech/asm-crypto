import Proofs.Ed25519PublicKey.X86LinkedReplay

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation FieldOperation)
open Crypto.SHA512Block.X86_64 (seedDecode)

def pointRoutine : PointOperation → LinkedRoutine
  | .addition => .pointAdd
  | .doubling => .pointDouble

def fieldRoutine : FieldOperation → LinkedRoutine
  | .add => .fieldAdd
  | .sub => .fieldSub
  | .mul => .fieldMul

theorem pointFetch (windows : Bool) (base : Val) (op : PointOperation) (s : Cpu) :
    Crypto.X86_64.FieldReplay.fetch seedDecode (pointImage op) (imageBase windows base (pointRoutine op)) s =
      routineFetch windows base (pointRoutine op) s := by cases op <;> rfl

theorem fieldOffset (windows : Bool) (base : Val) (op : PointOperation) (field : FieldOperation) :
    imageBase windows base (pointRoutine op) + BitVec.ofNat 64 (fieldTarget op field) =
      imageBase windows base (fieldRoutine field) := by
  cases windows <;> cases op <;> cases field <;>
    simp [imageBase, x86Profile, routineExtent, pointRoutine, fieldRoutine, fieldTarget, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem FieldPath.linked {windows base authority s out} (field : FieldOperation)
    (path : FieldPath field (imageBase windows base (fieldRoutine field)) authority s out) :
    LinkedPath windows base authority s out := by
  cases field
  · obtain ⟨events, run⟩ := path
    exact ⟨events, LinkedReplay.fromField (routine := .fieldAdd) (fun _ => rfl) run⟩
  · obtain ⟨events, run⟩ := path
    exact ⟨events, LinkedReplay.fromField (routine := .fieldSub) (fun _ => rfl) run⟩
  · obtain ⟨events, run⟩ := path
    exact ⟨events, LinkedReplay.fromMultiply (routine := .fieldMul) (fun _ => rfl) run⟩

attribute [local irreducible] pointReturned fieldCallReturned

set_option maxRecDepth 8192 in
private theorem pointCallLinked {windows base authority s} (op : PointOperation)
    (i : Fin (pointCallList op).length)
    (path : PointCallPath op i (imageBase windows base (pointRoutine op)) authority s) :
    LinkedPath windows base authority s (fieldCallReturned op i s) := by
  let field := (callAt op i).operation
  have callee : FieldPath field (imageBase windows base (fieldRoutine field)) authority
      (fieldCalled op i s) (fieldCallReturned op i s) := by
    rw [← fieldOffset windows base op field]
    exact path.field
  exact (LinkedPath.fromScalar (pointFetch windows base op) path.args).trans
    ((LinkedPath.fromCall (pointFetch windows base op) path.branch).trans (FieldPath.linked field callee))

set_option maxRecDepth 8192 in
theorem PointCoreExecution.linked {windows base authority s} (op : PointOperation)
    (execution : PointCoreExecution op (imageBase windows base (pointRoutine op)) authority s) :
    LinkedPath windows base authority s (pointReturned op s) := by
  have initial := LinkedPath.fromScalar (pointFetch windows base op) execution.entry
  have chain (n : Nat) (bound : n ≤ (pointCallList op).length) :
      LinkedPath windows base authority s (pointFieldPrefix op s n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      have fits : n < (pointCallList op).length := by omega
      rw [pointFieldPrefix, dif_pos fits]
      exact (ih (by omega)).trans (pointCallLinked op ⟨n, fits⟩ (execution.calls ⟨n, fits⟩))
  exact (chain _ (Nat.le_refl _)).trans (LinkedPath.fromScalar (pointFetch windows base op) execution.ret)

theorem multiplyOffsets (windows : Bool) (base : Val) :
    base + 2640#64 = imageBase windows base .pointMul ∧
    imageBase windows base .pointMul + 1504#64 = imageBase windows base .pointDouble ∧
    imageBase windows base .pointMul + 640#64 = imageBase windows base .pointAdd := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, BitVec.add_assoc]

set_option maxRecDepth 8192 in
private theorem mulRoundLinked {windows base authority s}
    (execution : MulRoundExecution (imageBase windows base .pointMul) authority s) :
    LinkedPath windows base authority s (mulRound s) := by
  have offsets := multiplyOffsets windows base
  have doubles : PointCoreExecution .doubling (imageBase windows base (pointRoutine .doubling))
      authority (mulDoubleEntry s) := by
    change PointCoreExecution .doubling (imageBase windows base .pointDouble) authority (mulDoubleEntry s)
    rw [← offsets.2.1]
    exact execution.doubleCore
  have adds : PointCoreExecution .addition (imageBase windows base (pointRoutine .addition))
      authority (mulAddEntry s) := by
    change PointCoreExecution .addition (imageBase windows base .pointAdd) authority (mulAddEntry s)
    rw [← offsets.2.2]
    exact execution.addCore
  have dArgs := LinkedPath.fromControlled (routine := .pointMul) (fun _ => rfl) execution.doubleArgs
  have dCall := LinkedPath.fromCall (routine := .pointMul) (fun _ => rfl) execution.doubleCall
  have aArgs := LinkedPath.fromControlled (routine := .pointMul) (fun _ => rfl) execution.addArgs
  have aCall := LinkedPath.fromCall (routine := .pointMul) (fun _ => rfl) execution.addCall
  have selection := LinkedPath.fromControlled (routine := .pointMul) (fun _ => rfl) execution.selection
  exact dArgs.trans (dCall.trans ((PointCoreExecution.linked .doubling doubles).trans
    (aArgs.trans (aCall.trans ((PointCoreExecution.linked .addition adds).trans selection)))))

attribute [local irreducible] mulRound mulReturned

set_option maxRecDepth 8192 in
theorem PointMulExecution.linked {windows base authority s}
    (native : PointMulExecution (base + 2640#64) authority s) :
    LinkedPath windows base authority s (mulReturned s) := by
  have execution : PointMulExecution (imageBase windows base .pointMul) authority s := by
    rw [← (multiplyOffsets windows base).1]
    exact native
  have initial := LinkedPath.fromControlled (routine := .pointMul) (fun _ => rfl) execution.entry
  have chain (n : Nat) (bound : n ≤ 256) : LinkedPath windows base authority s (mulPrefix s n) := by
    induction n with
    | zero => exact initial
    | succ n ih =>
      have next := mulRoundLinked (execution.round ⟨n, by omega⟩)
      exact (ih (by omega)).trans next
  exact (chain 256 (by decide)).trans (LinkedPath.fromControlled (routine := .pointMul) (fun _ => rfl) execution.ret)

end Crypto.Ed25519.PublicKey.X86_64
