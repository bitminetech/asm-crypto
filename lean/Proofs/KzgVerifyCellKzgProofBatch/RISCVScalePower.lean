import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleInput

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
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

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)

def powBase (c : Context) := CellRoutine.target (call .pow) c.base

attribute [local irreducible] entered powBase

structure Request (c : Context) (s : CPU) where
  child : Crypto.Kzg.FrPow.RISCV64.Invocation (powBase c)
  cpu : child.cpu = entered c s

def powerCost := Crypto.Kzg.FrPow.RISCV64.serialBound

def powered (c : Context) (s : CPU) := Crypto.Kzg.FrPow.RISCV64.serial (entered c s)

structure PowerRun (r : Request c s) (log : Events) : Prop where
  path : Crypto.Kzg.FrPow.RISCV64.LinkedReplay (powBase c) (entered c s) log (powered c s)
  size : log.length ≤ powerCost
  result : Crypto.Kzg.FrPow.RISCV64.SerialResult r.child (powered c s)



theorem Visit.publicCall (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    Crypto.Kzg.FrPow.RISCV64.PublicCall one.child two.child := by
  obtain ⟨a,b,d,sp,link⟩ := h.fields
  obtain ⟨a',b',d',sp',link'⟩ := g.fields
  rw [same] at sp
  constructor
  all_goals rw [one.cpu,two.cpu]
  · exact sp.trans sp'.symm
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact d.trans d'.symm
  · exact link.trans link'.symm
  · exact h.exp.trans g.exp.symm

theorem Request.run (r : Request c s) :
    PowerRun r (Crypto.Kzg.FrPow.RISCV64.serialEvents r.child.cpu) := by
  have path := r.child.serial_result.1
  have value := r.child.serial_result.2
  refine ⟨?_,Crypto.Kzg.FrPow.RISCV64.serial_events_bound _,?_⟩
  · unfold powered
    rw [← r.cpu]
    exact path
  · unfold powered
    rw [← r.cpu]
    exact value

#print axioms Request.run

theorem Request.pair (one : Request c s) (two : Request c t)
    (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t) (same : stack u = stack w) :
    ∃ log, PowerRun one log ∧ PowerRun two log := by
  have pub := h.publicCall g same one two
  have eq := Crypto.Kzg.FrPow.RISCV64.serial_events_public pub
  exact ⟨_,one.run,eq.symm ▸ two.run⟩

#print axioms Visit.publicCall
#print axioms Request.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
