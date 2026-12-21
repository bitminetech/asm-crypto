import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : CPU}

def launch (c : Context) (s : CPU) := Calls.entered call c.base (args (tested s))

def trace (_c : Context) (s : CPU) :=
  observations (code .test) s ++ observations (code .args) (tested s) ++
    [[Access.fetch (args (tested s)).pc 4]]

attribute [local irreducible] args tested

theorem Visit.path (h : Visit c l v k p x i s) : Path c s (trace c s) (launch c s) := by
  have first := h.cursor.path
  have placed := Blocks.sameImage h.cursor.image h.cursor.effect.2.1
  have after := Blocks.sameImage h.cursor.image h.ready.2.1
  have setup : Path c (tested s) (observations (code .args) (tested s)) (args (tested s)) := by
    unfold args
    exact replay (c := c) .args _ h.pc placed (by exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  have pre := first.append setup
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (args (tested s)) member
    h.ready.2.2.1 after.1.bytes after.2
  have step : Placed.Path .verify c.base (args (tested s))
      [(Calls.call call).accesses (args (tested s))]
      ((Calls.call call).step (args (tested s))) := .step fetch grant (.nil _)
  rw [seen,out] at step
  exact pre.append step

theorem Visit.paired (h : Visit c l v k p x i s) (g : Visit c l v k p x i t) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length = 7 := by
  have pc := h.cursor.pc.trans g.cursor.pc.symm
  have eq := (Control.same_trace s t pc).1
  have setup := args_trace _ _ (h.pc.trans g.pc.symm)
  have same : trace c s = trace c t := by
    rw [trace,trace,eq,setup,h.ready.2.2.1,g.ready.2.2.1]
  exact ⟨_,h.path,same.symm ▸ g.path,rfl⟩

theorem Visit.fields (h : Visit c l v k p x i s) :
    (launch c s).reg 10 = (cell l v i).base ∧
    (launch c s).reg 11 = (Transcript.field l v).base ∧
    (launch c s).reg 12 = (cell l v (i+1)).base ∧
    (launch c s).reg 2 = k.body ∧
    (launch c s).reg 1 = CellRoutine.link 4 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  have fields (z : CPU) :
      let q := Calls.entered call c.base z
      q.reg 10 = z.reg 10 ∧ q.reg 11 = z.reg 11 ∧ q.reg 12 = z.reg 12 ∧
      q.reg 2 = z.reg 2 ∧ q.reg 1 = CellRoutine.link 4 call c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  obtain ⟨aa,bb,dd,stack,link⟩ := fields (args (tested s))
  exact ⟨aa.trans a,bb.trans b,dd.trans d,stack.trans (keep.1.trans h.cursor.bank.sp),link⟩

#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
