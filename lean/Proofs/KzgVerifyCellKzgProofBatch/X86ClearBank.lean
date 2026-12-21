import Proofs.KzgVerifyCellKzgProofBatch.X86ClearRange

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : Cpu} {log : Events}
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open EthLib.Cryptography.Bls (Fr)
open Combination (Combined)

structure Bank (l : Layout) (v : Input) (p : Prefix) (u s : Cpu) : Prop where
  room : Room l v (stack u)
  sp : s.regs.get .rsp = (stack u).body
  work : s.regs.get .r15 = l.work + 8
  count : (Rows.count s).toNat = v.commitments.size
  columns : ∀ i : Fin 10, (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  retained : (byteView s.mem).read64 ((stack u).body + 88#64) = BitVec.ofNat 64 p.keys.size
  buffer : (byteView s.mem).read64 ((stack u).body + 80#64) = (Linear.pool l v).base

variable {rom : Rom} {front body : Events} {x : Fr}

theorem bank (d : Powers.Done c l v (stack u) p x s) (r : Combined c rom l v a u s front body t) :
    Bank l v p u t := by
  have b := d.bank
  have keep := r.site.saved r.body
  have mem := r.frame.localFrame_eq b.room.ready r.body
  have slot (off : Nat) (fit : off ≤ 112) := b.room.localWord mem off fit
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,?_,
    (slot 88 (by decide)).trans b.slots.count,?_⟩
  · have eq : Rows.count t = Rows.count s := by
      rw [Rows.count,Rows.count,keep.1,b.sp,byteView_read64,byteView_read64]
      exact slot 112 (by decide)
    exact (congrArg BitVec.toNat eq).trans b.count
  · intro i
    exact (slot (8 * i.val) (by omega)).trans (b.slots.pointers ⟨i.val,by omega⟩)
  · exact (slot 80 (by decide)).trans ((b.slots.pointers 10).trans (Linear.buffer l v))

theorem Bank.fields (b : Bank l v p u s) :
    word s 88 = BitVec.ofNat 64 p.keys.size ∧ word s 48 = (area l v).base := by
  rw [word,word,b.sp,byteView_read64,byteView_read64]
  exact ⟨b.retained,b.columns 6⟩

#print axioms bank
#print axioms Bank.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
