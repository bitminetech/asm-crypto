import Proofs.KzgExtendedCells.RISCVEncodeRun
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptScalar

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Serializer
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.Kzg.FrToBytes.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript (source scalar Converted converted)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort

def target (base : Address) := base - 6720#64
def link (base : Address) (y : Bool) := base + if y then 536#64 else 520#64

structure Site (parent : BorrowScope) (base : Address) (r : Region) (n i : Nat) (y : Bool)
    (c : Invocation (target base)) : Prop where
  input : inputRegion c.cpu = source r n i y
  output : outputRegion c.cpu = scalar r n i y
  returnTo : c.cpu.reg 1#5 = link base y
  apart : (stackRegion c.cpu).Disjoint r
  held : ∀ p, r.Contains p → parent.protected p
  protect : Nested.CanRead c parent
  use : Nested.CanUse c parent

variable {parent : BorrowScope} {base : Address} {r : Region} {n i tick : Nat} {y : Bool}
    {c d : Invocation (target base)}

theorem Site.same (h : Site parent base r n i y c) (g : Site parent base r n i y d)
    (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5) : SamePublic c d :=
  ⟨sp,congrArg Region.base (h.input.trans g.input.symm),
    congrArg Region.base (h.output.trans g.output.symm),h.returnTo.trans g.returnTo.symm⟩

theorem Site.value (h : Site parent base r n i y c) {env : MemorySchedule parent.protected}
    {m f : Machine} {es : List (List Access)} {u : CPU}
    (walk : Nested.Run (parent := parent) c env tick m es f u) :
    Converted r n i y c.cpu.mem u.mem := by
  apply converted
  · intro p hit away
    refine walk.kept p (h.held p hit) ?_
    rintro (dest | frame)
    · exact away (h.output ▸ dest)
    · exact h.apart p ⟨frame,hit⟩
  · rw [← h.output,← h.input]
    exact walk.result.bytes


theorem Site.pair (h : Site parent base r n i y c) (g : Site parent base r n i y d)
    (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (left right : MemorySchedule parent.protected) (time : Nat)
    (m₁ m₂ : Machine) (ram : ∀ p, parent.protected p → RAMWindow p 1)
    (board₁ : ScalarBoard m₁) (board₂ : ScalarBoard m₂)
    (init₁ : StateAgrees m₁ c.cpu) (init₂ : StateAgrees m₂ d.cpu)
    (code₁ : ∀ j : Image, ScheduledCode left j.bytes (j.address (target base)) c.cpu)
    (code₂ : ∀ j : Image, ScheduledCode right j.bytes (j.address (target base)) d.cpu) :
    ∃ es f₁ f₂ u v, Nested.Run (parent := parent) c left time m₁ es f₁ u ∧
      Nested.Run (parent := parent) d right time m₂ es f₂ v ∧
      Converted r n i y c.cpu.mem u.mem ∧
      Converted r n i y d.cpu.mem v.mem := by
  obtain ⟨es,f₁,u,one⟩ := Nested.run (parent := parent) c left time m₁ h.protect h.use ram board₁ init₁ code₁
  obtain ⟨fs,f₂,v,two⟩ := Nested.run (parent := parent) d right time m₂ g.protect g.use ram board₂ init₂ code₂
  have eq := Nested.public_events (h.same g sp) one.fixed two.fixed
  subst fs
  exact ⟨es,f₁,f₂,u,v,one,two,h.value one,g.value two⟩

#print axioms Site.pair
#print axioms Site.same
#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Serializer
