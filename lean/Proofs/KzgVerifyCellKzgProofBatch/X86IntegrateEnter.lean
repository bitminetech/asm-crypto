import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateVisit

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

def entered (c : Context) (s : Cpu) := launch c .interpolate (args (tested s))
def enterTrace (c : Context) (s : Cpu) :=
  Native.eventsFor (code .args) (tested s) ++ trace c .interpolate (args (tested s))

variable (h : Visit c l v p y es u i s)
include h

attribute [local irreducible] args tested

theorem Visit.args_path :
    Path c (tested s) (Native.eventsFor (code .args) (tested s)) (args (tested s)) := by
  have image := Blocks.sameImage h.cursor.image (h.cursor.effect h.test).2.1
  have pos := (h.cursor.effect h.test).2.2.1
  rw [if_pos h.lt] at pos
  unfold args
  exact replay (c := c) .args _ pos image h.rights

theorem Visit.site : Site c .interpolate (args (tested s)) := by
  have image := Blocks.sameImage h.cursor.image (h.cursor.effect h.test).2.1
  exact ⟨h.ready.2.2.1,h.args_path.keeps_code c.text image,
    h.ready.1.2.2.2.2.2.2.2.trans h.cursor.live,h.target,h.push⟩

theorem Visit.path : Path c (tested s) (enterTrace c s) (entered c s) :=
  h.args_path.append h.site.path

theorem Visit.paired (g : Visit c l v p y es w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (entered c s) ∧ Path c t log (entered c t) ∧ log.length = 12 := by
  obtain ⟨log,left,right,n⟩ := h.cursor.pair g.cursor same h.test g.test
  have sp := h.cursor.bank.sp.trans ((congrArg Stack.body same).trans g.cursor.bank.sp.symm)
  have first := h.cursor.effect h.test
  have second := g.cursor.effect g.test
  have pc : (tested s).rip = (tested t).rip := first.2.2.1.trans second.2.2.1.symm
  have setup := args_trace _ _ (first.1.2.2.2.2.2.2.2.trans h.cursor.live) (second.1.2.2.2.2.2.2.2.trans g.cursor.live)
    pc (first.1.1.trans (sp.trans second.1.1.symm))
  have callEq := h.site.paired g.site (h.ready.1.1.trans (sp.trans g.ready.1.1.symm))
  have eq : enterTrace c s = enterTrace c t := by rw [enterTrace,enterTrace,setup,callEq]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

theorem Visit.fields :
    (entered c s).regs.get .rdi = (CellRow.make l v i).poly.base ∧
    (entered c s).regs.get .rsi = (Shifts.cell l v i).base ∧
    (entered c s).regs.get .rdx = l.work + 8 + 266336#64 ∧
    (entered c s).regs.get .rsp = (stack u).body - 8#64 ∧
    (entered c s).mem.readSize .q ((entered c s).regs.get .rsp) = CellRoutine.link 5 (call c.adx .interpolate) c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  simp (config := {decide := true}) [entered,launch,Calls.entered,Regs.get_set_ne,a,b,d,
    keep.1,h.cursor.bank.sp,Crypto.X86_64.read64_write64]

#print axioms Visit.args_path
#print axioms Visit.site
#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
