import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

def entered (c : Context) (s : CPU) := launch c .interpolate (args (tested s))
def enterTrace (c : Context) (s : CPU) :=
  observations (code .args) (tested s) ++ trace c .interpolate (args (tested s))

variable (h : Visit c l v p y es u i s)
include h

attribute [local irreducible] args tested

theorem Visit.args_path :
    Path c (tested s) (observations (code .args) (tested s)) (args (tested s)) := by
  have image := Blocks.sameImage h.cursor.image (h.cursor.effect).2.1
  have pos := (h.cursor.effect).2.2.1
  rw [if_pos h.lt] at pos
  unfold args
  exact replay (c := c) .args _ pos image h.rights

theorem Visit.site : Site c .interpolate (args (tested s)) := by
  have image := Blocks.sameImage h.cursor.image (h.cursor.effect).2.1
  exact ⟨h.ready.2.2.1,Blocks.keep h.args_path image⟩

theorem Visit.path : Path c (tested s) (enterTrace c s) (entered c s) :=
  h.args_path.append h.site.path

theorem Visit.paired (g : Visit c l v p y es w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (entered c s) ∧ Path c t log (entered c t) ∧ log.length = 11 := by
  obtain ⟨log,left,right,n⟩ := h.cursor.pair g.cursor same
  have sp := h.cursor.bank.sp.trans ((congrArg Stack.body same).trans g.cursor.bank.sp.symm)
  have first := h.cursor.effect
  have second := g.cursor.effect
  have pc : (tested s).pc = (tested t).pc := first.2.2.1.trans second.2.2.1.symm
  have setup := args_trace _ _
    pc (first.1.1.trans (sp.trans second.1.1.symm))
  have callEq := h.site.paired g.site
  have eq : enterTrace c s = enterTrace c t := by rw [enterTrace,enterTrace,setup,callEq]
  refine ⟨_,left.append h.path,right.append (eq.symm ▸ g.path),?_⟩
  rw [List.length_append,n];rfl

theorem Visit.fields :
    (entered c s).reg 10 = (CellRow.make l v i).poly.base ∧
    (entered c s).reg 11 = (Shifts.cell l v i).base ∧
    (entered c s).reg 12 = l.work + 8 + 266336#64 ∧
    (entered c s).reg 2 = (stack u).body ∧
    (entered c s).reg 1 = CellRoutine.link 4 (call .interpolate) c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  have fields (z : CPU) :
      let q := Calls.entered (call .interpolate) c.base z
      q.reg 10 = z.reg 10 ∧ q.reg 11 = z.reg 11 ∧ q.reg 12 = z.reg 12 ∧
      q.reg 2 = z.reg 2 ∧ q.reg 1 = CellRoutine.link 4 (call .interpolate) c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  obtain ⟨aa,bb,dd,stack,link⟩ := fields (args (tested s))
  exact ⟨aa.trans a,bb.trans b,dd.trans d,stack.trans (keep.1.trans h.cursor.bank.sp),link⟩

#print axioms Visit.args_path
#print axioms Visit.site
#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
