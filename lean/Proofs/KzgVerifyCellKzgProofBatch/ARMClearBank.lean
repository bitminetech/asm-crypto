import Proofs.KzgVerifyCellKzgProofBatch.ARMClearRange

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : State} {log : Events}
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open EthLib.Cryptography.Bls (Fr)
open Combination (Combined)

structure Bank (l : Layout) (v : Input) (p : Prefix) (u s : State) : Prop where
  room : Room l v (stack u)
  sp : s.sp = (stack u).body
  work : s.readReg64 .x24 = l.work + 8
  count : (s.readReg64 .x26).toNat = v.commitments.size
  columns : ∀ i : Fin 10, s.mem.read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  retained : s.mem.read64 ((stack u).body + 88#64) = BitVec.ofNat 64 p.keys.size
  buffer : s.mem.read64 ((stack u).body + 80#64) = (Linear.pool l v).base

variable {rom : Rom} {front body : Events} {x : Fr}

theorem bank (d : Powers.Done c l v (stack u) p x s) (r : Combined c rom l v a u s front body t) :
    Bank l v p u t := by
  have b := d.bank
  have keep := r.site.saved r.body
  have mem := r.frame.localFrame_eq b.room.ready r.body
  have slot (off : Nat) (fit : off ≤ 112) := b.room.localWord mem off fit
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,?_,
    (slot 88 (by decide)).trans b.slots.count,?_⟩
  · exact (congrArg BitVec.toNat keep.2.2.2.2.2.2.2.2.1).trans b.count
  · intro i
    exact (slot (8 * i.val) (by omega)).trans (b.slots.pointers ⟨i.val,by omega⟩)
  · exact (slot 80 (by decide)).trans ((b.slots.pointers 10).trans (Linear.buffer l v))

theorem Bank.fields (b : Bank l v p u s) :
    word s 88 = BitVec.ofNat 64 p.keys.size ∧ word s 48 = (area l v).base := by
  rw [word,word,b.sp]
  exact ⟨b.retained,b.columns 6⟩

#print axioms bank
#print axioms Bank.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
