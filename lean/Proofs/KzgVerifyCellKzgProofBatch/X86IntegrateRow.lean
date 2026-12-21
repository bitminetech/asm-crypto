import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateBack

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

structure RowAccess (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  image : Installed c s
  grant : Grants c .init s
  step : ∀ {sum coeff j t prior}, Reach c l v p y es u i sum coeff (init s) j t prior →
    j < 64 → Permit c t
  target : canonical (c.base + 1322#64) = true
  back : ∀ {sum coeff t prior}, Reach c l v p y es u i sum coeff (init s) 64 t prior →
    Grants c .back t

structure InnerRun (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) (log : Events) (t : Cpu) : Prop where
  ran : ∃ head turns tail sum coeff w,
    log = head ++ turns ++ tail ∧ Path c s head (init s) ∧ head.length = 1 ∧
    Reach c l v p y es u i sum coeff (init s) 64 w turns ∧
    Back c l v p y es u i w ∧ Path c w tail (back w) ∧ tail.length = 2 ∧ t = back w

theorem RowAccess.paired (a : RowAccess c l v p y es u i s) (b : RowAccess c l v p y es w i t)
    (h : Complete c l v p y es u i s) (g : Complete c l v p y es w i t)
    (same : stack u = stack w) :
    ∃ log m n, InnerRun c l v p y es u i s log m ∧ InnerRun c l v p y es w i t log n := by
  obtain ⟨head,lh,rh,one⟩ := h.paired g same a.image b.image a.grant b.grant
  obtain ⟨sum,coeff,left⟩ := h.start a.image a.grant
  obtain ⟨other,more,right⟩ := g.start b.image b.grant
  have eq : sum = other := Except.ok.inj (left.data.row.prefixOK.symm.trans right.data.row.prefixOK)
  have eq' : coeff = more := Except.ok.inj (left.data.row.interp.symm.trans right.data.row.interp)
  subst other more
  have L : Supply c l v p y es u i sum coeff (init s) := ⟨left,a.step⟩
  have R : Supply c l v p y es w i sum coeff (init t) := ⟨right,b.step⟩
  obtain ⟨turns,m,n,x,z,_⟩ := L.full R same
  have last := x.state.done a.target (a.back x)
  have last' := z.state.done b.target (b.back z)
  obtain ⟨tail,lt,rt,two⟩ := last.pair last' same
  exact ⟨head ++ turns ++ tail,Integrate.back m,Integrate.back n,
    ⟨head,turns,tail,sum,coeff,m,rfl,lh,one,x,last,lt,two,rfl⟩,
    ⟨head,turns,tail,sum,coeff,n,rfl,rh,one,z,last',rt,two,rfl⟩⟩

def innerCost := 1 + 64 * costPerTerm + 2

variable {log : Events} (r : InnerRun c l v p y es u i s log t)
include r

theorem InnerRun.length : log.length = innerCost := by
  obtain ⟨_,_,_,_,_,_,rfl,_,one,h,_,_,two,_⟩ := r.ran
  rw [List.length_append,List.length_append,one,h.length,two]
  rfl

theorem InnerRun.next : Cursor c l v p y es u (i+1) t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,last,_,_,rfl⟩ := r.ran
  exact last.next

#print axioms RowAccess.paired
#print axioms InnerRun.length
#print axioms InnerRun.next
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
