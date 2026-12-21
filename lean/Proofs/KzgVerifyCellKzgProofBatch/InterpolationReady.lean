import Proofs.KzgVerifyCellKzgProofBatch.InterpolationBuffer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word outside_store)
open EthLib.Cryptography.Kzg (CosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (words)
open FrInverse (encodeValue)
open Table (Room)
open CellRow (make)

variable {l : Layout} {v : Input} {y : Values} {es : Array CosetEvals} {i : Nat}
  {k : Stack} {m n t : Arm64.Memory} {off : Nat}

structure ReadyRow (l : Layout) (v : Input) (y : Values) (es : Array CosetEvals) (i : Nat)
    (sum coeff : Array Fr) (m : Arm64.Memory) : Prop where
  row : Row l v y es i sum coeff
  next : Source l v y es (i+1) m
  values : words (make l v i).poly m 0 64 = coeff.toList.map encodeValue
  inner : Inner l v sum coeff row.power 0 m

theorem Frame.ready (f : Frame l v k i n t) (r : Room l v k)
    (prev : Progress l v y es i m) (inputs : Source l v y es i n)
    (same : Layout.StackOnly k m n)
    (call : Interpolate.Complete (make l v i).poly (roots l v) (Shifts.cell l v i) (inverse l v) n t) :
    ∃ sum coeff, ReadyRow l v y es i sum coeff t := by
  obtain ⟨sum,coeff,row,stored⟩ := prev.prepare f.lt
  refine ⟨sum,coeff,row,f.next r inputs,row.result inputs call,row.start r stored ?_⟩
  intro q hit
  exact (f.sum r q hit).trans ((r.space.unpublished same).2.1 q ((usable r).inside q hit))

def saved (k : Stack) (off : Nat) (l : Layout) (v : Input) (i : Nat) (m : Arm64.Memory) :=
  m.write64 (k.body + BitVec.ofNat 64 off) (make l v i).poly.base

theorem pointer (r : Room l v k) (fit : off + 8 ≤ k.localFrame.bytes)
    (same : Unchanged (saved k off l v i m) t k.localFrame) :
    t.read64 (k.body + BitVec.ofNat 64 off) = (make l v i).poly.base := by
  have valid := Stack.local_valid r.space.room
  have eq : Unchanged (saved k off l v i m) t (regionSlice k.localFrame off 8) :=
    fun q hit => same q (regionSlice_inside _ _ _ valid fit q hit)
  exact (keep_word eq (regionSlice_valid _ _ _ valid fit)).trans
    (VerifyBlobKzgProofBatch.StackSlots.same _ _ _)

theorem saved_word (r : Room l v k) (fit : off + 8 ≤ k.localFrame.bytes)
    (same : Unchanged (saved k off l v i m) t k.localFrame) (a : Nat) (le : a + 8 ≤ off) :
    t.read64 (k.body + BitVec.ofNat 64 a) = m.read64 (k.body + BitVec.ofNat 64 a) := by
  have valid := Stack.local_valid r.space.room
  have small : a + 8 ≤ k.localFrame.bytes := by omega
  have sep := regionSlices_disjoint _ a 8 off 8 valid le fit
  have eq : Unchanged m t (regionSlice k.localFrame a 8) := by
    intro q hit
    exact (same q (regionSlice_inside _ _ _ valid small q hit)).trans
      (outside_store _ _ (regionSlice_valid _ _ _ valid fit) q (fun bad => sep q ⟨hit,bad⟩))
  exact keep_word eq (regionSlice_valid _ _ _ valid small)

#print axioms Frame.ready
#print axioms pointer
#print axioms saved_word
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
