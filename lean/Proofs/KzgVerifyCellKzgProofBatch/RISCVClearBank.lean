import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearRange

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
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open EthLib.Cryptography.Bls (Fr)
open Combination (Combined before before_sp initial_effect)
open VerifyBlobKzgProofBatch.StackSlots (other)

structure Bank (l : Layout) (v : Input) (p : Prefix) (u s : CPU) : Prop where
  room : Room l v (stack u)
  sp : s.reg 2 = (stack u).body
  work : s.reg 22 = l.work + 8
  count : (s.reg 24).toNat = v.commitments.size
  columns : ∀ i : Fin 10, s.mem.read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
    (Columns.area l v i.val).base
  retained : s.mem.read64 ((stack u).body + 88#64) = BitVec.ofNat 64 p.keys.size
  buffer : s.reg 18 = (Linear.pool l v).base
  extent : s.reg 20 = BitVec.ofNat 64 (39208 + 32*v.commitments.size)
  repeated : s.mem.read64 ((stack u).body + 80#64) = BitVec.ofNat 64 v.commitments.size

variable {rom : Rom} {front body : Events} {x : Fr}

theorem bank (d : Powers.Done c l v (stack u) p x s) (r : Combined c rom l v a u s front body t) :
    Bank l v p u t := by
  have b := d.bank
  have keep := r.site.saved r.body
  have mem := r.frame.localFrame_eq b.room.ready r.body
  have slot (off : Nat) (fit : off ≤ 112) := b.room.localWord mem off fit
  have init := initial_effect s
  have st : (before .proofs s).reg 2 = (stack u).body := (before_sp _ _).trans b.sp
  have stored : (before .proofs s).mem = s.mem.write64 ((stack u).body + 80#64) (s.reg 24) := by
    rw [before,init.2.2.2.2.2.2.2,b.sp]
  refine ⟨b.room,keep.1.trans st,keep.2.2.2.2.2.2.1.trans (init.2.2.2.2.2.1.trans b.work),
    (congrArg BitVec.toNat (keep.2.2.2.2.2.2.2.2.trans init.2.2.2.2.2.2.1)).trans b.count,
    ?_,?_,keep.2.2.1.trans r.site.setup.buf,keep.2.2.2.2.1.trans r.site.setup.extent,?_⟩
  · intro i
    refine (slot (8 * i.val) (by omega)).trans ?_
    rw [stored]
    refine (other _ _ _ _ _ ?_).trans (b.slots.pointers ⟨i.val,by omega⟩)
    intro j
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · refine (slot 88 (by decide)).trans ?_
    rw [stored]
    refine (other _ _ _ _ _ ?_).trans b.slots.count
    intro j
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · refine (slot 80 (by decide)).trans ?_
    rw [stored,VerifyBlobKzgProofBatch.StackSlots.same,← b.count,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Bank.fields (b : Bank l v p u s) :
    word s 88 = BitVec.ofNat 64 p.keys.size ∧ word s 48 = (area l v).base := by
  rw [word,word,b.sp]
  exact ⟨b.retained,b.columns 6⟩

#print axioms bank
#print axioms Bank.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
