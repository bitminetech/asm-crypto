import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearBank

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : CPU} {log : Events}
open Crypto.BlsMillerLoop (Unchanged Stack)

theorem Bank.move (b : Bank l v p u s) (keep : Arrays.Keep s t)
    (mem : ∀ off : Nat, (off ≤ 88) →
      t.mem.read64 ((stack u).body + BitVec.ofNat 64 off) =
        s.mem.read64 ((stack u).body + BitVec.ofNat 64 off)) :
    Bank l v p u t := by
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,?_,
    (mem 88 (by decide)).trans b.retained,keep.2.2.1.trans b.buffer,keep.2.2.2.2.1.trans b.extent,
    (mem 80 (by decide)).trans b.repeated⟩
  · exact (congrArg BitVec.toNat keep.2.2.2.2.2.2.2.2).trans b.count
  · intro i
    exact (mem (8 * i.val) (by omega)).trans (b.columns i)

theorem Range.bank (r : Range c (area l v).base p.keys.size s log t)
    (b : Batch p a v) (h : Bank l v p u s) : Bank l v p u t := by
  apply h.move r.keep
  have safe : Unchanged s.mem t.mem (stack u).localFrame := by
    intro q hit
    exact r.outside b h.room q (fun bad => h.room.space.scratch q
      ⟨Stack.local_in h.room.space.room q hit,
       (Columns.usable h.room.space.valid h.room.ready 6 (by decide)).inside q bad⟩)
  intro off small
  exact h.room.localWord safe off (by omega)

theorem Bank.reset (h : Bank l v p u s) :
    Bank l v p u (index s) := by
  obtain ⟨keep,_,_,mem⟩ := index_effect s
  apply h.move keep
  intro off small
  rw [mem]

theorem Bank.index_frame (_h : Bank l v p u s) :
    Layout.StackOnly (stack u) s.mem (index s).mem := by
  rw [(index_effect s).2.2.2]
  exact fun _ _ => rfl

#print axioms Bank.move
#print axioms Range.bank
#print axioms Bank.reset
#print axioms Bank.index_frame
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
