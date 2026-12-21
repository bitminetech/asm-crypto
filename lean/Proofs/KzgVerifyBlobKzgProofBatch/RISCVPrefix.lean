import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Initial (records)
open Initialize (frame first)
open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchResult (required)

/-- Physical entry conditions for rejection before the first row. -/
structure Prefix (base : Address) (i : Public) (s : CPU) : Prop where
  args : Entrance.Arguments i.layout s
  space : Caller.Space i.layout i.arg (frame s)
  contents : Caller.Contents i.layout i.arg s.mem
  rights : Entrance.Access i.program i.arg s
  alignedSP : (s.reg 2).toNat % 16 = 0
  held : Caller.Borrow i.scope i.layout i.arg (frame s)
  memory : Memory i.program s
  baseEq : i.context.base = base
  profile : i.context.profile = Binding.placement i.context.image
  aligned : base.toNat % 2 = 0
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1
  fit : (⟨base,byteLength (Calls.bytes i.context.profile) + 2⟩ : Region).Valid
  stack : i.context.stack = (frame s).child
  inputs : ∀ j q, (i.layout.source j).Contains q → i.scope.shared q
  exclusive : ∀ q, i.scope.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (frame s).full.Contains q
  separate : ∀ q, i.scope.shared q → ¬ i.scope.exclusive q

/-- Short capacity and either count mismatch need no callee or later-loop grants. -/
theorem Prefix.call {base : Address} {i : Public} {s : CPU} (entry : Prefix base i s)
    (early : i.arg.capacity < required i.arg.blobs.size ∨
      i.arg.commitments.size ≠ i.arg.blobs.size ∨ i.arg.proofs.size ≠ i.arg.blobs.size) :
    ∃ c : Call base, c.info = i ∧ c.cpu = s := by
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
  let plan : Validation.Plan i.scope i.ticks i.context i.rom i.layout i.arg 0 s := by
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
      entry.fit,entry.stack,entry.inputs,entry.exclusive,entry.separate,fun h => (reject h).elim⟩
  exact ⟨⟨i,s,admission⟩,rfl,rfl⟩

#print axioms Prefix.call
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
