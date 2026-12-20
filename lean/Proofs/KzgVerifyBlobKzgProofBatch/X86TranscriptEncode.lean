import Proofs.KzgExtendedCells.X86EncodeRun
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptScalar

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Serializer
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.Kzg.FrToBytes.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript (source scalar Converted converted)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)

def target (base : Address) := base - 9184#64
def link (base : Address) (y : Bool) := base + if y then 622#64 else 594#64

structure Site (parent : BorrowScope) (base : Address) (r : Region) (n i : Nat) (y : Bool)
    (c : Invocation (target base)) : Prop where
  input : inputRegion c.cpu = source r n i y
  output : outputRegion c.cpu = scalar r n i y
  returnTo : c.cpu.mem.readSize .q (stack c.cpu) = link base y
  apart : (ownedStack c.cpu).Disjoint r
  held : ∀ p, r.Contains p → parent.protected p
  protect : Nested.CanRead c parent
  use : Nested.CanUse c parent

variable {parent : BorrowScope} {base : Address} {r : Region} {n i tick : Nat} {y : Bool}
    {c d : Invocation (target base)}

theorem Site.same (h : Site parent base r n i y c) (g : Site parent base r n i y d)
    (sp : stack c.cpu = stack d.cpu) : SamePublic c d :=
  ⟨sp,congrArg Region.base (h.input.trans g.input.symm),
    congrArg Region.base (h.output.trans g.output.symm),h.returnTo.trans g.returnTo.symm⟩

theorem residue_view (m : Mem) (p : Address) :
    BatchInverse.residue (byteView m) p = (Crypto.P256.ModAdd.X86_64.readLimbs m p).value := by
  simp only [BatchInverse.residue,Crypto.P256.ModAdd.ARM64.readLimbs,
    Crypto.P256.ModAdd.X86_64.readLimbs]

theorem Site.value (h : Site parent base r n i y c) {env : Crypto.X86_64.Environment parent}
    {es : List Event} {u : Cpu}
    (walk : Nested.Run (parent := parent) c env tick es u) :
    Converted r n i y (byteView c.cpu.mem) (byteView u.mem) := by
  apply converted
  · intro p hit away
    refine congrArg (fun b => some (none,b)) (walk.kept p (h.held p hit) ?_)
    rintro (frame | dest)
    · exact h.apart p ⟨frame,hit⟩
    · exact away (h.output ▸ dest)
  · rw [← h.output,← h.input,residue_view,residue_view]
    exact walk.result.bytes


theorem Site.pair (h : Site parent base r n i y c) (g : Site parent base r n i y d)
    (sp : stack c.cpu = stack d.cpu)
    (left right : Crypto.X86_64.Environment parent) (time : Nat) :
    ∃ es u v, Nested.Run (parent := parent) c left time es u ∧
      Nested.Run (parent := parent) d right time es v ∧
      Converted r n i y (byteView c.cpu.mem) (byteView u.mem) ∧
      Converted r n i y (byteView d.cpu.mem) (byteView v.mem) := by
  obtain ⟨es,u,one⟩ := Nested.run (parent := parent) c left time h.protect h.use
  obtain ⟨fs,v,two⟩ := Nested.run (parent := parent) d right time g.protect g.use
  have eq := Nested.public_events (h.same g sp) one.fixed two.fixed
  subst fs
  exact ⟨es,u,v,one,two,h.value one,g.value two⟩

#print axioms Site.pair
#print axioms Site.same
#print axioms residue_view
#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Serializer
