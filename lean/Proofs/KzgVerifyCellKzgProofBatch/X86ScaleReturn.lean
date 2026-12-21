import Proofs.KzgVerifyCellKzgProofBatch.X86ScalePower

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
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

variable {r : Request c s} {log : Events}

private theorem call_regs (c : Context) (m : Cpu) :
    let r := Calls.entered (call c.adx .pow) c.base m
    r.regs.get .rbx = m.regs.get .rbx ∧ r.regs.get .rbp = m.regs.get .rbp ∧
    r.regs.get .r12 = m.regs.get .r12 ∧ r.regs.get .r13 = m.regs.get .r13 ∧
    r.regs.get .r14 = m.regs.get .r14 ∧ r.regs.get .r15 = m.regs.get .r15 := by
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne]

attribute [local irreducible] args tested

theorem Visit.resume (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    (powered c s).rip = c.base + 1714#64 := by
  have ret := child.result.pc
  rw [r.cpu] at ret
  exact ret.trans h.fields.2.2.2.2

theorem Visit.saved (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    Arrays.Keep s (powered c s) := by
  have ret := child.result
  have savedRegs := ret.saved
  have stackEq := ret.stack
  rw [r.cpu] at savedRegs stackEq
  have prior := h.ready.1
  have sp := stackEq.trans (congrArg (· + 8#64) h.fields.2.2.2.1)
  simp only [BitVec.sub_add_cancel] at sp
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := call_regs c (args (tested s))
  obtain ⟨_,b0,b1,b2,b3,b4,b5,_⟩ := prior
  exact ⟨sp.trans h.cursor.bank.sp.symm,(savedRegs 0).trans (a0.trans b0),
    (savedRegs 1).trans (a1.trans b1),(savedRegs 2).trans (a2.trans b2),
    (savedRegs 3).trans (a3.trans b3),(savedRegs 4).trans (a4.trans b4),
    (savedRegs 5).trans (a5.trans b5),ret.live.trans h.cursor.live.symm⟩

#print axioms Visit.resume
#print axioms Visit.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
