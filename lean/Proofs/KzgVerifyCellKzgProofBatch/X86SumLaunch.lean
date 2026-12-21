import Proofs.KzgVerifyCellKzgProofBatch.X86SumVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

def launch (c : Context) (s : Cpu) := Calls.entered call c.base (args (located s))

def trace (_c : Context) (s : Cpu) :=
  Native.eventsFor (code .args) (located s) ++
    [((args (located s)).rip,Calls.call call,Calls.callPush (args (located s)))]

attribute [local irreducible] args located

theorem Visit.path (h : Visit c l v p y u i s) : Path c (located s) (trace c s) (launch c s) := by
  have placed := Blocks.sameImage h.fetch.image h.fetch.effect.2.2.1
  have live := h.ready.1.2.2.2.2.2.2.2.trans h.fetch.live
  have setup : Path c (located s) (Native.eventsFor (code .args) (located s)) (args (located s)) := by
    unfold args
    exact replay (c := c) .args _ h.fetch.effect.1 placed h.rights
  have after := setup.keeps_code c.text placed
  have step := Placed.call_replay (base := c.base) (args (located s)) (member c.adx)
    h.ready.2.2.1 after live h.target h.push
  exact setup.append (Native.lift step)

theorem Visit.paired (h : Visit c l v p y u i s) (g : Visit c l v p y w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length = 13 := by
  obtain ⟨log,left,right,n⟩ := h.fetch.paired g.fetch same
  have sp := h.fetch.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans g.fetch.bank.sp.symm)
  have addr := h.fetch.effect.2.1.1.trans (sp.trans g.fetch.effect.2.1.1.symm)
  have setup := args_trace _ _ (h.fetch.effect.2.1.2.2.2.2.2.2.2.trans h.fetch.live) (g.fetch.effect.2.1.2.2.2.2.2.2.2.trans g.fetch.live)
    (h.fetch.effect.1.trans g.fetch.effect.1.symm) addr
  have eq : trace c s = trace c t := by
    rw [trace,trace,setup,h.ready.2.2.1,g.ready.2.2.1,Calls.callPush,Calls.callPush,h.ready.1.1,g.ready.1.1,sp]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

theorem Visit.fields (h : Visit c l v p y u i s) :
    (launch c s).regs.get .rdi = (Totals.cell l v h.index).base ∧
    (launch c s).regs.get .rsi = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base ∧
    (launch c s).regs.get .rdx = (stack u).body + 128#64 ∧
    (launch c s).regs.get .rsp = (stack u).body - 8#64 ∧
    (launch c s).mem.readSize .q ((launch c s).regs.get .rsp) = CellRoutine.link 5 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  simp (config := {decide := true}) [launch,Calls.entered,Regs.get_set_ne,a,b,d,
    keep.1,h.fetch.bank.sp,Crypto.X86_64.read64_write64]

#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
