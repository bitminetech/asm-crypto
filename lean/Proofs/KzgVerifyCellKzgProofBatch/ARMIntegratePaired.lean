import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateTurn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open VerifyBlobKzgProofBatch.ARM64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total


theorem mul_count (c : Context) (s : State) : (mulTrace c s).length = 7 := by
  rw [mulTrace,List.length_append];rfl

theorem add_count (c : Context) (s : State) : (addTrace c s).length = 5 := by
  rw [addTrace,List.length_append];rfl

def nextLog (s : State) := decodedEvents (code .next) s

theorem next_count (s : State) : (nextLog s).length = 3 := by rfl

attribute [local irreducible] mulTrace addTrace copyLog nextLog

theorem Permit.paired (left : Permit c s) (right : Permit c t)
    (h : Tick c l v p y es u i j sum coeff s) (g : Tick c l v p y es w i j sum coeff t)
    (lt : j < 64) (same : stack u = stack w) :
    ∃ head mul mid add write tail,
      Turn c l v p y es u i j sum coeff s head mul mid add write tail ∧
      Turn c l v p y es w i j sum coeff t head mul mid add write tail := by
  have a := left.mul h lt
  have b := right.mul g lt
  obtain ⟨mul,m,n⟩ := a.paired b same
  have d := left.add (a.result m)
  have e := right.add (b.result n)
  obtain ⟨add,o,pair⟩ := d.paired e same
  have first := a.factor.paired b.factor same
  have second := d.visit.paired e.visit same
  have third := d.copy_same e same left.last.store.write right.last.store.write
  have lp := d.posted left.last.store
  have rp := e.posted right.last.store
  have fourth : nextLog (writeback c s) = nextLog (writeback c t) := by
    unfold nextLog writeback
    exact lp.same_trace rp same
  have size : (mulTrace c s).length + mul.length + (addTrace c (multiplied c s)).length +
      add.length + (copyLog (added c (multiplied c s))).length + (nextLog (writeback c s)).length =
      costPerTerm := by
    rw [mul_count,m.length,add_count,o.length,copy_count,next_count]
    rfl
  have lpath : Path c (writeback c s) (nextLog (writeback c s)) (next c s) := by
    unfold next nextLog writeback
    exact lp.path left.last.next
  have rpath : Path c (writeback c t) (nextLog (writeback c t)) (next c t) := by
    unfold next nextLog writeback
    exact rp.path right.last.next
  exact ⟨mulTrace c s,mul,addTrace c (multiplied c s),add,copyLog (added c (multiplied c s)),nextLog (writeback c s),
    ⟨left,a,d,a.factor.enter,m,d.visit.enter,o,(d.copy_path left.last.store).1,lpath,size⟩,
    ⟨right,b,e,first.symm ▸ b.factor.enter,n,second.symm ▸ e.visit.enter,pair,
      third.symm ▸ (e.copy_path right.last.store).1,fourth.symm ▸ rpath,size⟩⟩

#print axioms mul_count
#print axioms add_count
#print axioms next_count
#print axioms Permit.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
