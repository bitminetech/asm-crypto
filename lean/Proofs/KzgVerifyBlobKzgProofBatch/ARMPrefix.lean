import Proofs.KzgVerifyBlobKzgProofBatch.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)
local notation "Machine" => Crypto.ARM64.CallFrame.State
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Initial (records)
open Initialize (frame first)
open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchResult (required)

/-- Physical entry conditions for rejection before the first row. -/
structure Prefix (base : Address) (i : Public) (s : State) : Prop where
  args : Entrance.Arguments i.layout s
  space : Caller.Space i.layout i.arg (frame s)
  contents : Caller.Contents i.layout i.arg s.mem
  rights : Entrance.Access i.program i.arg s
  alignedSP : s.sp.toNat % 16 = 0
  held : Caller.Borrow i.scope i.layout i.arg (frame s)
  memory : Memory i.program s
  baseEq : i.context.base = base
  profile : i.context.profile = Binding.placement i.context.image
  aligned : base.toNat % 4 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  fit : (⟨base,byteLength arm64Instructions⟩ : Region).Valid
  stack : i.context.stack = (frame s).child
  inputs : ∀ j q, (i.layout.source j).Contains q → i.scope.shared q
  exclusive : ∀ q, i.scope.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (frame s).full.Contains q
  separate : ∀ q, i.scope.shared q → ¬ i.scope.exclusive q

/-- Short capacity and either count mismatch need no callee or later-loop grants. -/
theorem Prefix.call {base : Address} {i : Public} {s : State} (entry : Prefix base i s)
    (early : i.arg.capacity < required i.arg.blobs.size ∨
      i.arg.commitments.size ≠ i.arg.blobs.size ∨ i.arg.proofs.size ≠ i.arg.blobs.size) (fp : BitVec 32) :
    ∃ c : Call base, c.info = i ∧ c.cpu = s ∧ c.fpcr = fp := by
  have fail : ¬ Entrance.Matched i.arg := by
    rintro ⟨room,cs,ps⟩
    rcases early with small | bad | bad
    · exact Nat.not_lt.mpr room small
    · exact bad cs
    · exact bad ps
  have reject : ¬ (i.layout.buffers i.arg).Valid i.arg :=
    fun ok => fail ⟨ok.ready.enough,ok.commitments,ok.proofs⟩
  have setup : Initialize.Setup i.program i.layout i.arg s :=
    ⟨entry.args,entry.space,entry.contents,entry.rights,fun h => (fail h).elim⟩
  let plan : Validation.Plan i.scope i.context i.rom i.layout i.arg 0 s := by
    refine ⟨⟨⟨⟨setup,entry.alignedSP,?_,?_,?_⟩,entry.held,?_,?_⟩,?_⟩,?_⟩
    · intro start
      exact (reject start.valid).elim
    · intro _ _ _ _ _ turn
      exact (reject turn.valid).elim
    · intro _ _ _ _ _ _ turn
      exact (reject turn.valid).elim
    · intro _ _ _ path
      exact (reject path.launch.valid).elim
    · intro _ _ _ _ path
      exact (reject path.launch.valid).elim
    · intro _ _ _ _ path
      exact (reject path.valid).elim
    · intro _ _ _ _ _ _ path
      exact (reject path.seed.valid).elim
  have admission : Admission base i s :=
    ⟨plan,entry.memory,entry.baseEq,entry.profile,entry.aligned,entry.link,
      entry.fit,entry.stack,entry.inputs,entry.exclusive,entry.separate⟩
  exact ⟨⟨i,s,fp,admission⟩,rfl,rfl,rfl⟩

#print axioms Prefix.call
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
