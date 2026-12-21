import Proofs.KzgVerifyCellKzgProofBatch.X86SumAccess

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

private theorem callSaved (z : Cpu) (c : Context) :
    let w := Calls.entered call c.base z
    w.regs.get .rbx = z.regs.get .rbx ∧ w.regs.get .rbp = z.regs.get .rbp ∧
    w.regs.get .r12 = z.regs.get .r12 ∧ w.regs.get .r13 = z.regs.get .r13 ∧
    w.regs.get .r14 = z.regs.get .r14 ∧ w.regs.get .r15 = z.regs.get .r15 := by
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne]

theorem Site.returned (h : Site c l v p y u i s) :
    (result c s).rip = c.base + 1080#64 ∧
    (result c s).regs.get .rsp = (stack u).body := by
  have ret := h.effect.1
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  rw [ret.stack,h.visit.fields.2.2.2.1,BitVec.sub_add_cancel]

theorem Site.saved (h : Site c l v p y u i s) :
    Arrays.Keep s (result c s) := by
  have ret := h.effect.1
  have sp := h.returned.2.trans h.visit.fetch.bank.sp.symm
  obtain ⟨a,b,d,e,f,g⟩ := callSaved (args (located s)) c
  obtain ⟨_,sa,sb,sd,se,sf,sg,_⟩ := h.visit.ready.1
  unfold launch at ret
  exact ⟨sp,ret.dest.trans (a.trans sa),ret.source.trans (b.trans sb),
    ret.count.trans (d.trans sd),ret.index.trans (e.trans se),ret.input.trans (f.trans sf),
    ret.output.trans (g.trans sg),ret.live.trans h.visit.fetch.live.symm⟩

#print axioms Site.returned
#print axioms Site.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
