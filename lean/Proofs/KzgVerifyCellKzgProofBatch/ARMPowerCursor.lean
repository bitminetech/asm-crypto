import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerControl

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

open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Cursor (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 732#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x i s.mem
  pos : 0 < i
  idx : (s.readReg64 .x28).toNat = i
  dest : s.readReg64 .x27 = (cell l v 0).base
  live : s.status = .Running

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : State} {x : Fr} {p : Prefix} {i : Nat}

theorem Seed.start (h : Seed c l v k s) (b : Bank l v k p s) (start : Progress l v x 0 s.mem) :
    Cursor c l v k p x 1 (seeded s) := by
  refine ⟨h.effect.2.1,Blocks.keep h.run h.image,h.bank b,h.progress start,by decide,
    ?_,h.effect.2.2.1,h.effect.1.2.2.2.2.2.2.2.2.2.trans h.live⟩
  rw [h.effect.2.2.2.1];rfl

def tested (s : State) := runDecoded (code .test) s

theorem Cursor.effect (h : Cursor c l v k p x i s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).pc = c.base + (if i < v.commitments.size then 740#64 else 768#64) ∧
    (tested s).readReg64 .x28 = s.readReg64 .x28 ∧ (tested s).readReg64 .x27 = s.readReg64 .x27 := by
  rw [tested,Control.branch,h.idx,h.bank.count,h.pc]
  split <;> simp only [Arrays.Keep,State.setPC,State.setPState,State.readReg64,BitVec.add_assoc,and_self,true_and,and_true] <;> rfl

theorem Cursor.path (h : Cursor c l v k p x i s) :
    Path c s (decodedEvents (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image ((h.effect).1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Cursor.pair (h : Cursor c l v k p x i s) (g : Cursor c l v k p x i t) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans g.bank.sp.symm
  have idx := BitVec.eq_of_toNat_eq (h.idx.trans g.idx.symm)
  have count := BitVec.eq_of_toNat_eq (h.bank.count.trans g.bank.count.symm)
  have eq := (Control.same_trace s t pc sp idx count).1
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

#print axioms Seed.start
#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
