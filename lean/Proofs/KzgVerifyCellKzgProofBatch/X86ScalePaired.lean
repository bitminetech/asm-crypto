import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleTurn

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

open VerifyBlobKzgProofBatch.X86_64.Multiply (cost)
attribute [local irreducible] back powered multiplied mulEntry entered cost powerCost

theorem mul_count (c : Context) (s : Cpu) : (mulTrace c s).length = 8 := by
  rw [mulTrace,List.length_append];rfl

theorem Permit.paired (left : Permit c s) (right : Permit c t)
    (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) :
    ∃ log, Turn c l v p y es u i s log ∧ Turn c l v p y es w i t log := by
  obtain ⟨one⟩ := left.request
  obtain ⟨two⟩ := right.request
  obtain ⟨head,a,b,n⟩ := h.paired g same
  obtain ⟨pow,lh,rh⟩ := one.pair two h g same
  have first := left.mul (h.tick lh left.image)
  have second := right.mul (g.tick rh right.image)
  have eq := first.factor.paired second.factor same
  obtain ⟨mul,L,R⟩ := first.paired second same
  have endL := first.back L left.after left.target left.rights
  have endR := second.back R right.after right.target right.rights
  obtain ⟨tail,tl,tr,k⟩ := endL.pair endR same
  have len : (head ++ pow ++ mulTrace c (powered c s) ++ mul ++ tail).length ≤ cycleCost := by
    simp only [List.length_append,n,mul_count,L.length,k]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left lh.size _) _) _) _
  refine ⟨_,⟨h,first,endL,?_,len⟩,⟨g,second,endR,?_,len⟩⟩
  · exact ⟨one,head,pow,_,mul,tail,rfl,a,lh,first.factor.enter,L,tl⟩
  · exact ⟨two,head,pow,_,mul,tail,rfl,b,rh,eq.symm ▸ second.factor.enter,R,tr⟩

theorem Turn.outside {log : Events} (h : Turn c l v p y es u i s log)
    (q : Address) (free : ¬(stack u).full.Contains q)
    (temp : ¬(Accumulator.temporary l v).Contains q) (away : ¬(Scaling.area l v).Contains q) :
    (byteView (next c s).mem).cells q = (byteView s.mem).cells q := by
  obtain ⟨_,_,_,_,_,_,_,_,pow,_,_,_⟩ := h.ran
  have loc := Scaling.location h.visit.cursor.bank.room h.visit.lt
  exact (h.last.outside q free).trans ((h.site.outside q free (fun bad => away (loc.2 q bad))).trans
    (h.visit.outside pow q free temp))

#print axioms mul_count
#print axioms Permit.paired
#print axioms Turn.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
