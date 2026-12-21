import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleInput

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)

def powBase (c : Context) := CellRoutine.target (call .pow) c.base

attribute [local irreducible] entered powBase

structure Request (c : Context) (s : State) where
  child : Crypto.Kzg.FrPow.ARM64.Invocation (powBase c)
  cpu : child.cpu = entered c s

def powerCost := Crypto.Kzg.FrPow.ARM64.stepBound

def powered (c : Context) (s : State) := Crypto.Kzg.FrPow.ARM64.powerResult (entered c s)

structure PowerRun (r : Request c s) (log : Events) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (Crypto.Kzg.FrPow.ARM64.imageAt (powBase c)) (entered c s) log (powered c s)
  size : log.length ≤ powerCost
  result : Crypto.Kzg.FrPow.ARM64.Execution (powBase c) (entered c s) (powered c s)



theorem Visit.publicCall (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    Crypto.Kzg.FrPow.ARM64.PublicCall one.child.cpu two.child.cpu := by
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


theorem Request.pair (one : Request c s) (two : Request c t)
    (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t) (same : stack u = stack w) :
    ∃ log, PowerRun one log ∧ PowerRun two log := by
  have pub := h.publicCall g same one two
  obtain ⟨log,size,L,R⟩ := Crypto.Kzg.FrPow.ARM64.paired one.child two.child pub
  have bound : log.length ≤ powerCost := size.le.trans (Crypto.Kzg.FrPow.ARM64.count_bound _)
  have l := one.child.execute
  have r := two.child.execute
  rw [one.cpu] at L l
  rw [two.cpu] at R r
  exact ⟨log,⟨L,bound,l⟩,⟨R,bound,r⟩⟩

#print axioms Visit.publicCall
#print axioms Request.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
