import Proofs.KzgInterpolate.X86InverseSerial
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleInput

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

def powBase (c : Context) := CellRoutine.target (call c.adx .pow) c.base

attribute [local irreducible] entered powBase

structure Request (c : Context) (s : Cpu) where
  child : Crypto.Kzg.FrPow.X86_64.Invocation (powBase c)
  cpu : child.cpu = entered c s
  auth : child.authority = c.auth

def powerCost := Crypto.Kzg.FrPow.X86_64.stepBound

def powered (c : Context) (s : Cpu) := Crypto.Kzg.FrPow.X86_64.serial (entered c s)

structure PowerRun (r : Request c s) (log : Events) : Prop where
  path : Crypto.Kzg.FrPow.X86_64.LinkedReplay (powBase c) c.auth (entered c s) log (powered c s)
  size : log.length ≤ powerCost
  result : Crypto.Kzg.FrPow.X86_64.SerialResult r.child (powered c s)



theorem Visit.publicCall (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    Crypto.Kzg.FrPow.X86_64.PublicCall one.child two.child := by
  obtain ⟨a,b,d,sp,link⟩ := h.fields
  obtain ⟨a',b',d',sp',link'⟩ := g.fields
  rw [same] at sp
  constructor
  all_goals rw [one.cpu,two.cpu]
  · exact sp.trans sp'.symm
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact d.trans d'.symm
  · exact h.exp.trans g.exp.symm
  · exact link.trans link'.symm

open private Crypto.Kzg.BatchInverse.X86_64.Inversion.widen from Proofs.KzgInterpolate.X86InverseSerial

theorem Request.run (r : Request c s) :
    PowerRun r (Crypto.Kzg.FrPow.X86_64.serialEvents r.child.cpu) := by
  have path := r.child.serial_trace
  have value := r.child.finish_result
  refine ⟨?_,Crypto.Kzg.FrPow.X86_64.serial_bound _,?_⟩
  · unfold powered
    rw [← r.cpu,← r.auth]
    exact Crypto.Kzg.BatchInverse.X86_64.Inversion.widen path
  · unfold powered
    rw [← r.cpu]
    exact value

#print axioms Request.run

theorem Request.pair (one : Request c s) (two : Request c t)
    (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t) (same : stack u = stack w) :
    ∃ log, PowerRun one log ∧ PowerRun two log := by
  have pub := h.publicCall g same one two
  have eq := Crypto.Kzg.FrPow.X86_64.trace_public pub
  exact ⟨_,one.run,eq.symm ▸ two.run⟩

#print axioms Visit.publicCall
#print axioms Request.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
