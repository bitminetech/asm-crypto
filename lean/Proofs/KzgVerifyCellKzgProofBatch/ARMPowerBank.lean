import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerTrace

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.Kzg.FrInverse.ARM64 (copyAt copiedAt copy_literal)
open Crypto.Poly1305.ARM64 (run_append)

open Table (Prefix Slots Room)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (inside)

structure Bank (l : Layout) (v : Input) (k : Stack) (p : Prefix) (s : State) : Prop where
  room : Room l v k
  sp : s.sp = k.body
  work : s.readReg64 .x24 = l.work + 8
  count : (s.readReg64 .x26).toNat = v.commitments.size
  slots : Slots l v k p s.mem

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : State} {x : Fr} {p : Prefix}

theorem Bank.transfer (b : Bank l v k p s) (keep : Arrays.Keep s t)
    (same : Unchanged s.mem t.mem k.localFrame) : Bank l v k p t := by
  refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,b.slots.keep b.room same⟩
  exact (congrArg BitVec.toNat keep.2.2.2.2.2.2.2.2.1).trans b.count

theorem Bank.dest (b : Bank l v k p s) :
    s.mem.read64 (s.sp + 40#64) = (cell l v 0).base := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
