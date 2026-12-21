import Proofs.KzgVerifyCellKzgProofBatch.X86ClearBank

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
open Crypto.BlsMillerLoop (Unchanged Stack)

theorem Bank.move (b : Bank l v p u s) (keep : Arrays.Keep s t)
    (mem : ∀ off : Nat, (off ≤ 88 ∨ off = 112) →
      (byteView t.mem).read64 ((stack u).body + BitVec.ofNat 64 off) =
        (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 off)) :
    Bank l v p u t := by
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,?_,
    (mem 88 (by decide)).trans b.retained,
    (mem 80 (by decide)).trans b.buffer⟩
  · have eq : Rows.count t = Rows.count s := by
      rw [Rows.count,Rows.count,keep.1,b.sp,byteView_read64,byteView_read64]
      exact mem 112 (by decide)
    exact (congrArg BitVec.toNat eq).trans b.count
  · intro i
    exact (mem (8 * i.val) (by omega)).trans (b.columns i)

theorem Range.bank (r : Range c (area l v).base p.keys.size s log t)
    (b : Batch p a v) (h : Bank l v p u s) : Bank l v p u t := by
  apply h.move r.keep
  have safe : Unchanged (byteView s.mem) (byteView t.mem) (stack u).localFrame := by
    intro q hit
    exact r.outside b h.room q (fun bad => h.room.space.scratch q
      ⟨Stack.local_in h.room.space.room q hit,
       (Columns.usable h.room.space.valid h.room.ready 6 (by decide)).inside q bad⟩)
  intro off small
  exact h.room.localWord safe off (by omega)

theorem Bank.reset (h : Bank l v p u s) (live : s.ms = none) :
    Bank l v p u (index s) := by
  obtain ⟨keep,_,_,mem⟩ := index_effect s live
  apply h.move keep
  intro off small
  rw [mem,byteView_write64,h.sp]
  apply VerifyBlobKzgProofBatch.StackSlots.other
  intro i
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Bank.index_frame (h : Bank l v p u s) (live : s.ms = none) :
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (index s).mem) := by
  rw [(index_effect s live).2.2.2,byteView_write64,h.sp]
  exact h.room.localWrite _ _ _ (by decide)

#print axioms Bank.move
#print axioms Range.bank
#print axioms Bank.reset
#print axioms Bank.index_frame
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
