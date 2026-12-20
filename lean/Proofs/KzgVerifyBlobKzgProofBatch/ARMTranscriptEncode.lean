import Proofs.KzgExtendedCells.ARMEncodeRun
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptScalar

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Serializer
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.Kzg.FrToBytes.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript (source scalar Converted converted)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)

def target (base : Address) := base - 7424#64
def link (base : Address) (y : Bool) := base + if y then 516#64 else 500#64

structure Site (parent : BorrowScope) (base : Address) (r : Region) (n i : Nat) (y : Bool)
    (c : Invocation (target base)) : Prop where
  input : inputRegion c.cpu = source r n i y
  output : outputRegion c.cpu = scalar r n i y
  returnTo : c.cpu.readReg64 .lr = link base y
  apart : (stackRegion c.cpu).Disjoint r
  held : ∀ p, r.Contains p → parent.protected p
  protect : Nested.CanRead c parent
  use : Nested.CanUse c parent

variable {parent : BorrowScope} {base : Address} {r : Region} {n i tick : Nat} {y : Bool}
    {c d : Invocation (target base)}

theorem Site.same (h : Site parent base r n i y c) (g : Site parent base r n i y d)
    (sp : c.cpu.sp = d.cpu.sp) : SamePublic c d :=
  ⟨sp,congrArg Region.base (h.input.trans g.input.symm),
    congrArg Region.base (h.output.trans g.output.symm),h.returnTo.trans g.returnTo.symm⟩

theorem Site.value (h : Site parent base r n i y c) {env : BorrowEnvironment parent (fun _ => True)}
    {fp : BitVec 32} {es : List InstructionObservation} {u : State}
    (walk : Nested.Run (parent := parent) c env tick fp es u) :
    Converted r n i y c.cpu.mem u.mem := by
  apply converted
  · intro p hit away
    refine walk.kept p (h.held p hit) ?_
    rintro (frame | dest)
    · exact h.apart p ⟨frame,hit⟩
    · exact away (h.output ▸ dest)
  · rw [← h.output,← h.input]
    exact walk.result.bytes


theorem Site.pair (h : Site parent base r n i y c) (g : Site parent base r n i y d)
    (sp : c.cpu.sp = d.cpu.sp)
    (left right : BorrowEnvironment parent (fun _ => True)) (time : Nat) (fp1 fp2 : BitVec 32) :
    ∃ es u v, Nested.Run (parent := parent) c left time fp1 es u ∧
      Nested.Run (parent := parent) d right time fp2 es v ∧
      Converted r n i y c.cpu.mem u.mem ∧
      Converted r n i y d.cpu.mem v.mem := by
  obtain ⟨es,u,one⟩ := Nested.run (parent := parent) c left time fp1 h.protect h.use
  obtain ⟨fs,v,two⟩ := Nested.run (parent := parent) d right time fp2 g.protect g.use
  have eq := Nested.public_events (h.same g sp) one.fixed two.fixed
  subst fs
  exact ⟨es,u,v,one,two,h.value one,g.value two⟩

#print axioms Site.pair
#print axioms Site.same
#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Serializer
