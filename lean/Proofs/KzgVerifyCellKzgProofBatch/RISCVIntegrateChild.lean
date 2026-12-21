import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationView
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateEnter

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

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
def target (c : Context) := CellRoutine.target (call .interpolate) c.base
def budget := Crypto.Kzg.Interpolate.RISCV64.limit Crypto.Kzg.Interpolate.RISCV64.stepBound

attribute [local irreducible] entered target

open Crypto.Kzg.Interpolate.RISCV64 (FullEnvironment scope fullScope)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)

structure Request (c : Context) (s : CPU) where
  child : Crypto.Kzg.Interpolate.RISCV64.FullCall (target c)
  cpu : child.cpu = entered c s
  env : Crypto.Kzg.Interpolate.RISCV64.FullEnvironment (target c) child.cpu

  holds : Address → Prop
  cover : ∀ q, (scope (target c) child.cpu).protected q → holds q
  stable : ∀ q, holds q → Holds env.schedule q

variable {r : Request c s} {log : Events}

structure Run (r : Request c s) (log : Events) (t : CPU) : Prop where
  path : ∃ (e : FullEnvironment (target c) r.child.cpu) (actual : CPU),
    Crypto.Kzg.Interpolate.RISCV64.Native r.child e log actual ∧
    (∀ q, r.holds q → Holds e.schedule q) ∧ t = view (Crypto.Kzg.Interpolate.RISCV64.retained r.holds) actual
  bound : log.length ≤ budget

theorem Run.returned (h : Run r log t) :
    Crypto.Kzg.Interpolate.RISCV64.Returned (target c) (entered c s) t := by
  rw [← r.cpu]
  obtain ⟨_,_,native,_,rfl⟩ := h.path
  exact native.returned.restrict r.cover

theorem Run.keeps (h : Run r log t) {q : Address} (held : r.holds q)
    (free : ¬(fullScope (target c) r.child.cpu).exclusive q) :
    t.mem.cells q = r.child.cpu.mem.cells q := by
  obtain ⟨_,_,native,keep,rfl⟩ := h.path
  rw [Crypto.BlsHashToG2Point.RISCV64.Stages.exclusive_cell (sc := Crypto.Kzg.Interpolate.RISCV64.retained r.holds) _ q held]
  exact native.keeps (keep q held) free


theorem Visit.shared (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    Crypto.Kzg.Interpolate.RISCV64.PublicCall one.child.toCall two.child.toCall := by
  obtain ⟨d,a,b,sp,link⟩ := h.fields
  obtain ⟨e,f,z,sq,ret⟩ := g.fields
  constructor <;> simp only [one.cpu,two.cpu]
  · exact sp.trans ((congrArg Stack.body same).trans sq.symm)
  · exact b.trans z.symm
  · exact a.trans f.symm
  · exact d.trans e.symm
  · exact link.trans ret.symm

theorem Visit.child_pair (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    ∃ log m n, Run one log m ∧ Run two log n := by
  obtain ⟨log,m,n,left,right,bound⟩ := Crypto.Kzg.Interpolate.RISCV64.bounded_pair
    (a := one.child) (b := two.child) one.env two.env (h.shared g same one two)
  exact ⟨log,_,_,⟨⟨one.env,m,left,one.stable,rfl⟩,bound⟩,
    ⟨⟨two.env,n,right,two.stable,rfl⟩,bound⟩⟩

#print axioms Run.keeps
#print axioms Run.returned
#print axioms Visit.shared
#print axioms Visit.child_pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
