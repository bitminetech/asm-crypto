import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeSerial
import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateEnter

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
def profile (c : Context) : Crypto.Kzg.Interpolate.X86_64.Profile :=
  if c.adx then .sha else .baseline

def target (c : Context) := CellRoutine.target (call c.adx .interpolate) c.base
def budget (c : Context) := Crypto.Kzg.Interpolate.X86_64.limit (Crypto.Kzg.Interpolate.X86_64.stepBound (profile c))

structure Request (c : Context) (s : Cpu) where
  child : Crypto.Kzg.Interpolate.X86_64.FullCall (profile c) (target c)
  cpu : child.cpu = entered c s
  protect : ∀ {sc : Crypto.Baseline.BorrowScope}, Crypto.HMACSHA256.X86_64.ScopedAuthority sc c.auth →
    ∀ q, (Crypto.Kzg.Interpolate.X86_64.fullScope (profile c) (target c) child.cpu).protected q → sc.protected q
  writes : ∀ {sc : Crypto.Baseline.BorrowScope}, Crypto.HMACSHA256.X86_64.ScopedAuthority sc c.auth →
    ∀ q, (Crypto.Kzg.Interpolate.X86_64.fullScope (profile c) (target c) child.cpu).exclusive q → sc.exclusive q

def Request.env (r : Request c s) :
    Crypto.Kzg.Interpolate.X86_64.FullEnvironment (profile c) (target c) r.child.cpu :=
  Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs.stationary _

variable {r : Request c s} {log : Events}

structure Run (r : Request c s) (log : Events) (t : Cpu) : Prop where
  native : Crypto.Kzg.Interpolate.X86_64.Native r.child r.env log t
  bound : log.length ≤ budget c

theorem Run.returned (h : Run r log t) :
    Crypto.Kzg.Interpolate.X86_64.Returned (profile c) (target c) (entered c s) t := by
  rw [← r.cpu]
  exact h.native.returned

attribute [local irreducible] entered

theorem Visit.shared (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    Crypto.Kzg.Interpolate.X86_64.PublicCall one.child.toCall two.child.toCall := by
  obtain ⟨d,a,b,sp,link⟩ := h.fields
  obtain ⟨e,f,z,sq,ret⟩ := g.fields
  constructor <;> simp only [one.cpu,two.cpu]
  · rw [sp,sq,same]
  · exact b.trans z.symm
  · exact a.trans f.symm
  · exact d.trans e.symm
  · exact link.trans ret.symm

theorem Visit.child_pair (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    ∃ log m n, Run one log m ∧ Run two log n := by
  obtain ⟨log,m,n,left,right,bound⟩ := Crypto.Kzg.Interpolate.X86_64.bounded_pair
    (a := one.child) (b := two.child) one.env two.env (h.shared g same one two)
  exact ⟨log,m,n,⟨left,bound⟩,⟨right,bound⟩⟩

#print axioms Run.returned
#print axioms Visit.shared
#print axioms Visit.child_pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
