import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerTrace

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)
open VerifyBlobKzgProofBatch.RISCV64.Seed (copies tick advance written)
open Crypto.BlsG1Neg (copied_words_memory)

open Table (Prefix Slots Room)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (inside)

structure Bank (l : Layout) (v : Input) (k : Stack) (p : Prefix) (s : CPU) : Prop where
  room : Room l v k
  sp : s.reg 2 = k.body
  work : s.reg 22 = l.work + 8
  count : (s.reg 24).toNat = v.commitments.size
  slots : Slots l v k p s.mem

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : CPU} {x : Fr} {p : Prefix}

theorem Bank.transfer (b : Bank l v k p s) (keep : Arrays.Keep s t)
    (same : Unchanged s.mem t.mem k.localFrame) : Bank l v k p t := by
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,b.slots.keep b.room same⟩
  exact (congrArg BitVec.toNat keep.2.2.2.2.2.2.2.2).trans b.count

theorem Bank.dest (b : Bank l v k p s) :
    s.mem.read64 (s.reg 2 + 40#64) = (cell l v 0).base := by
  rw [b.sp,base]
  exact b.slots.pointers 5

theorem Seed.frame (h : Seed c l v k s) :
    Unchanged s.mem (seeded s).mem k.localFrame := by
  intro q hit
  exact h.effect.2.2.2.2.frame q (fun bad => h.room.space.scratch q
    ⟨Stack.local_in h.room.space.room q hit,inside h.room h.pos q bad⟩)

theorem Seed.bank (h : Seed c l v k s) (b : Bank l v k p s) :
    Bank l v k p (seeded s) := by
  exact b.transfer h.effect.1 h.frame

theorem Seed.progress (h : Seed c l v k s) (init : Progress l v x 0 s.mem) :
    Progress l v x 1 (seeded s).mem := by
  exact init.seed h.room h.pos h.pool h.effect.2.2.2.2 (fun _ _ => rfl)

theorem Seed.outside (h : Seed c l v k s) (q : Address)
    (_stack : ¬k.full.Contains q) (away : ¬(cell l v 0).Contains q) :
    (seeded s).mem.cells q = s.mem.cells q := by
  exact h.effect.2.2.2.2.frame q away

#print axioms Bank.transfer
#print axioms Bank.dest
#print axioms Seed.frame
#print axioms Seed.bank
#print axioms Seed.progress
#print axioms Seed.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
