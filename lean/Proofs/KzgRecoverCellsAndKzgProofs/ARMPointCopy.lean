import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointStore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

abbrev Copy (p : Stage) (c : Context) (l : Layout) (v : Input) (i : Nat)
    (s : State) (log : Log) (t : State) :=
  ProductCopy.Result p c (source l v) (target l v i) s log t

attribute [local irreducible] move

theorem Produced.copied (h : Produced p c l v u ys i s) (hi : i < 8192)
    (copy : Copy p c l v i (move p .prepare s) log t) :
    Advanced p l v u ys i t ∧ t.pc = c.base + BitVec.ofNat 64 (offset p .next) := by
  obtain ⟨k,m,_⟩ := prepared p s
  have prep := h.same k m
  have value : residue (move p .prepare s).mem (source l v) =
      encodeValue (Pointwise.term v ys.toArray p i hi) := by rw [m];exact h.value hi
  refine ⟨prep.wrote hi copy.keep value copy.data,?_⟩
  cases p <;> exact copy.pc

theorem Produced.pair (h : Produced p c l v u ys i s) (g : Produced p c l v w ys i t)
    (hi : i < 8192) (top : (stack u).body = (stack w).body)
    (a : CopyAccess c (move p .prepare s)) (b : CopyAccess c (move p .prepare t)) :
    events p .prepare s = events p .prepare t ∧
    ∃ log r z, Copy p c l v i (move p .prepare s) log r ∧ Copy p c l v i (move p .prepare t) log z := by
  have sp := h.sp.trans (top.trans g.sp.symm)
  refine ⟨prepare_trace p s t (h.pc.trans g.pc.symm) sp,?_⟩
  have first := (prepared p s).1.1
  have second := (prepared p t).1.1
  exact (h.ready a).paired (g.ready b) (Pointwise.fits h.data.table.room hi false)
    (first.trans (sp.trans second.symm))

#print axioms Produced.copied
#print axioms Produced.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
