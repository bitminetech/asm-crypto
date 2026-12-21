import Proofs.KzgVerifyBlobKzgProofBatch.X86Equal

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Initial (records)
open Initialize (frame first)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (hasADX)

open Crypto.Kzg.BatchResult (required)

/-- Physical entry conditions for rejection before the first row. -/
structure Prefix (base : Address) (i : Public) (s : Cpu) : Prop where
  args : Entrance.Arguments i.layout s
  space : Caller.Space i.layout i.arg (frame s)
  contents : Caller.Contents i.layout i.arg (Crypto.X86_64.byteView s.mem)
  rights : Entrance.Access i.program i.arg s
  alignedSP : (s.regs.get .rsp).toNat % 16 = 8
  slot : Caller.ReturnSlot i.layout i.arg (frame s)
  backPC : canonical (i.context.base + BitVec.ofNat 64 (x86Site .validate).offset) = true
  held : Caller.Borrow i.scope i.layout i.arg (frame s)
  memory : Memory i.program s
  baseEq : i.context.base = base
  profile : i.context.profile = Binding.placement i.context.image
  feature : i.context.adx = hasADX
  sha : i.context.image.accelerated = i.context.adx
  direction : s.flags.df = false
  fit : (⟨base,byteLength (Calls.bytes i.context.adx i.context.profile)⟩ : Region).Valid
  stack : i.context.stack = (frame s).child
  inputs : ∀ j q, (i.layout.source j).Contains q → i.scope.shared q
  exclusive : ∀ q, i.scope.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (frame s).full.Contains q
  separate : ∀ q, i.scope.shared q → ¬ i.scope.exclusive q

/-- Short capacity and either count mismatch need no callee or later-loop grants. -/
theorem Prefix.call {base : Address} {i : Public} {s : Cpu} (entry : Prefix base i s)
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
  let plan : Validation.Plan i.scope i.context i.rom i.layout i.arg 0 s := by
    refine ⟨⟨⟨⟨setup,entry.alignedSP,entry.slot,entry.backPC,?_,?_,?_⟩,entry.held,?_,?_⟩,?_⟩,?_⟩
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
    ⟨plan,entry.memory,entry.baseEq,entry.profile,entry.feature,entry.sha,
      entry.direction,entry.fit,entry.stack,entry.inputs,entry.exclusive,entry.separate,fun h => (reject h).elim⟩
  exact ⟨⟨i,s,admission⟩,rfl,rfl⟩

#print axioms Prefix.call
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
