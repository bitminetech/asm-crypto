import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateRowFrame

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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.ChaCha20.X86_64 (execute)

attribute [local irreducible] advance placed added multiplied init back entered

variable {protect : Address → Prop} {log : Events}

structure Access (protect : Address → Prop) (h : Visit c l v p y es u i s) (r : Request c s) : Prop where
  held : ∀ q, (stack u).full.Contains q ∨ (l.scratch v).Contains q → r.holds q
  extra : ∀ q, protect q → r.holds q
  after : ∀ {xs body m}, Interpolation h r xs body m → RowAccess c l v p y es u i m

structure RowRun (protect : Address → Prop) (c : Context) (l : Layout) (v : Input)
    (p : Prefix) (y : Values) (es : Array CosetEvals) (u : Cpu) (i : Nat)
    (s : Cpu) (log : Events) (t : Cpu) : Prop where
  ran : ∃ (h : Visit c l v p y es u i s) (r : Request c s), ∃ xs body turns m,
    log = xs ++ body ++ turns ∧ (∀ q, protect q → r.holds q) ∧
    Interpolation h r xs body m ∧ InnerRun c l v p y es u i m turns t

theorem Access.paired {first : Visit c l v p y es u i s} {second : Visit c l v p y es w i t}
    {one : Request c s} {two : Request c t} {other : Address → Prop}
    (a : Access protect first one) (b : Access other second two) (same : stack u = stack w) :
    ∃ log m n, RowRun protect c l v p y es u i s log m ∧ RowRun other c l v p y es w i t log n := by
  obtain ⟨xs,body,m,n,L,R⟩ := Interpolation.paired first second same one two a.held b.held
  obtain ⟨turns,x,z,lh,rh⟩ := (a.after L).paired (b.after R) L.result R.result same
  exact ⟨xs ++ body ++ turns,x,z,
    ⟨first,one,xs,body,turns,m,rfl,a.extra,L,lh⟩,⟨second,two,xs,body,turns,n,rfl,b.extra,R,rh⟩⟩

def rowCost (c : Context) := 12 + budget c + innerCost
attribute [local irreducible] budget innerCost

variable (r : RowRun protect c l v p y es u i s log t)
include r

theorem RowRun.next : Cursor c l v p y es u (i+1) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,inner⟩ := r.ran
  exact inner.next

theorem RowRun.keep : Arrays.Keep s t := by
  obtain ⟨h,_,_,_,_,_,_,_,interp,inner⟩ := r.ran
  exact (h.saved interp.child).trans (inner.keep interp.result)

theorem RowRun.bound : log.length ≤ rowCost c := by
  obtain ⟨_,_,_,_,_,_,rfl,_,interp,inner⟩ := r.ran
  rw [List.length_append,List.length_append,interp.count,inner.length]
  exact Nat.add_le_add_right (Nat.add_le_add_left interp.child.bound _) _

#print axioms Access.paired
#print axioms RowRun.next
#print axioms RowRun.keep
#print axioms RowRun.bound
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
