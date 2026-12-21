import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open VerifyBlobKzgProofBatch.ARM64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.ARM64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : State} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}


attribute [local irreducible] args tested launch result advance

theorem Back.next (h : Back c l v k p x i s) :
    Cursor c l v k p x (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,idx⟩ := h.effect
  refine ⟨pc,Blocks.keep h.path h.image,?_,?_,Nat.succ_pos _,h.nextIndex,
    idx.2.trans h.dest,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · exact h.bank.transfer keep (by rw [mem]; exact fun _ _ => rfl)
  · rw [mem];exact h.data

theorem Site.back (h : Site c l v u p x i s) (sep : Separated c l v (stack u))
    {es : Log} (ran : Run h.child es) :
    Back c l v (stack u) p x (i+1) (result c s) := by
  have keep := h.saved ran
  exact ⟨(h.returned ran).1,h.installed sep,h.bank ran,h.progress,
    (congrArg BitVec.toNat keep.2.1).trans h.visit.cursor.idx,
    keep.2.2.trans h.visit.cursor.dest,keep.1.2.2.2.2.2.2.2.2.2.trans h.visit.cursor.live⟩

structure Done (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (s : State) : Prop where
  pc : s.pc = c.base + 768#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x v.commitments.size s.mem
  live : s.status = .Running

theorem Cursor.done (h : Cursor c l v k p x i s) (endAt : i = v.commitments.size) :
    Done c l v k p x (tested s) := by
  subst i
  obtain ⟨keep,mem,pc,_⟩ := h.effect
  rw [if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨pc,Blocks.sameImage h.image mem,h.bank.transfer keep ?_,?_,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.data

theorem Begin.done (h : Begin c l v k p x s) (zero : v.commitments.size = 0) :
    Done c l v k p x (branch s) := by
  obtain ⟨keep,mem,pc⟩ := h.gate.effect
  rw [if_pos zero] at pc
  exact ⟨pc,Blocks.sameImage h.gate.image mem,h.state.1,by rw [zero];exact h.state.2,keep.2.2.2.2.2.2.2.2.2.trans h.gate.live⟩

#print axioms Back.next
#print axioms Site.back
#print axioms Cursor.done
#print axioms Begin.done
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
