import Proofs.KzgVerifyCellKzgProofBatch.X86PowerTrace

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words inserted_regs inserted_pc inserted_live)

open Table (Prefix Slots Room)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (inside)
open VerifyBlobKzgProofBatch.StackSlots (other)

structure Bank (l : Layout) (v : Input) (k : Stack) (p : Prefix) (s : Cpu) : Prop where
  room : Room l v k
  sp : s.regs.get .rsp = k.body
  work : s.regs.get .r15 = l.work + 8
  count : (Rows.count s).toNat = v.commitments.size
  slots : Slots l v k p (byteView s.mem)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : Cpu} {x : Fr} {p : Prefix}

theorem Bank.transfer (b : Bank l v k p s) (keep : Arrays.Keep s t)
    (same : Unchanged (byteView s.mem) (byteView t.mem) k.localFrame) : Bank l v k p t := by
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,b.slots.keep b.room same⟩
  have eq := b.room.localWord same 112 (by decide)
  rw [← b.sp,← byteView_read64,← byteView_read64] at eq
  rw [Rows.count,keep.1]
  exact (congrArg BitVec.toNat eq).trans b.count

theorem Bank.dest (b : Bank l v k p s) :
    s.mem.readSize .q (s.regs.get .rsp + 40#64) = (cell l v 0).base := by
  rw [b.sp,base,byteView_read64]
  exact b.slots.pointers 5

theorem Seed.frame (h : Seed c l v k s) :
    Unchanged (byteView s.mem) (byteView (copied s).mem) k.localFrame := by
  intro q hit
  exact h.effect.2.2.2.frame q (fun bad => h.room.space.scratch q
    ⟨Stack.local_in h.room.space.room q hit,inside h.room h.pos q bad⟩)

theorem Seed.reset (h : Seed c l v k s) :
    byteView (seeded s).mem = (byteView (copied s).mem).write64 (k.body + 104#64) 1#64 := by
  rw [h.effect.2.2.1,counter,h.sp,byteView_write64]

theorem Seed.bank (h : Seed c l v k s) (b : Bank l v k p s) :
    Bank l v k p (seeded s) := by
  have keep := h.effect.1
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,?_⟩
  · have eq := b.room.localWord h.frame 112 (by decide)
    have orig := b.count
    rw [Rows.count,b.sp,byteView_read64] at orig
    rw [Rows.count,keep.1,b.sp,byteView_read64,h.reset,other _ _ _ _ _ (by decide +kernel)]
    exact (congrArg BitVec.toNat eq).trans orig
  · rw [h.reset]
    exact (b.slots.keep b.room h.frame).localWrite _ _ (.inr rfl)

theorem Seed.progress (h : Seed c l v k s) (init : Progress l v x 0 (byteView s.mem)) :
    Progress l v x 1 (byteView (seeded s).mem) := by
  apply init.seed h.room h.pos h.pool h.effect.2.2.2
  intro q hit
  rw [h.reset]
  exact h.room.localWrite _ 104#64 _ (by decide) q (fun bad => h.room.space.scratch q ⟨bad,hit⟩)

theorem Seed.outside (h : Seed c l v k s) (q : Address)
    (stack : ¬k.full.Contains q) (away : ¬(cell l v 0).Contains q) :
    (byteView (seeded s).mem).cells q = (byteView s.mem).cells q := by
  rw [h.reset]
  exact (h.room.localWrite _ 104#64 _ (by decide) q stack).trans (h.effect.2.2.2.frame q away)

#print axioms Bank.transfer
#print axioms Bank.dest
#print axioms Seed.frame
#print axioms Seed.bank
#print axioms Seed.progress
#print axioms Seed.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
