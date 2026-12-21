import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateAddPair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

attribute [local irreducible] added addEntry total addBase

private theorem callSaved (z : Cpu) (c : Context) :
    let w := Calls.entered (call c.adx .add) c.base z
    w.regs.get .rbx = z.regs.get .rbx ∧ w.regs.get .rbp = z.regs.get .rbp ∧
    w.regs.get .r12 = z.regs.get .r12 ∧ w.regs.get .r13 = z.regs.get .r13 ∧
    w.regs.get .r14 = z.regs.get .r14 ∧ w.regs.get .r15 = z.regs.get .r15 := by
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne]

theorem AddSite.returned (h : AddSite c l v p y es u i j sum coeff s) :
    (added c s).rip = c.base + 1478#64 ∧
    (added c s).regs.get .rsp = (stack u).body := by
  have ret := h.effect.1
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  rw [ret.stack,h.visit.fields.2.2.2.1,BitVec.sub_add_cancel]

theorem AddSite.saved (h : AddSite c l v p y es u i j sum coeff s) :
    Arrays.Keep s (added c s) := by
  have ret := h.effect.1
  have sp := h.returned.2.trans h.visit.term.bank.sp.symm
  obtain ⟨a,b,d,e,f,g⟩ := callSaved (total s) c
  obtain ⟨_,sa,sb,sd,se,sf,sg,_⟩ := h.visit.ready.1
  unfold addEntry launch at ret
  exact ⟨sp,ret.dest.trans (a.trans sa),ret.source.trans (b.trans sb),
    ret.count.trans (d.trans sd),ret.index.trans (e.trans se),ret.input.trans (f.trans sf),
    ret.output.trans (g.trans sg),ret.live.trans h.visit.term.live.symm⟩

#print axioms AddSite.returned
#print axioms AddSite.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
