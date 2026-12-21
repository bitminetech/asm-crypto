import Proofs.KzgVerifyCellKzgProofBatch.X86PowerBack

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

open VerifyBlobKzgProofBatch.StackSlots (other)

attribute [local irreducible] args tested launch result advance

theorem Back.next (h : Back c l v k p x i s) :
    Cursor c l v k p x (i+1) (advance s) := by
  obtain ⟨pc,keep,mem,idx⟩ := h.effect
  refine ⟨pc,h.path.keeps_code c.text h.image,?_,?_,Nat.succ_pos _,h.nextIndex,
    keep.2.2.2.2.2.2.2.trans h.live⟩
  · have b := h.bank
    refine ⟨b.room,keep.1.trans b.sp,keep.2.2.2.2.2.2.1.trans b.work,?_,?_⟩
    · have count := b.count
      rw [Rows.count,byteView_read64] at count
      rw [Rows.count,keep.1,byteView_read64,mem,Crypto.X86_64.byteView_write64,Rows.addr,
        other _ _ _ _ _ (by decide +kernel)]
      exact count
    · rw [mem,Crypto.X86_64.byteView_write64,Rows.addr,b.sp]
      exact b.slots.localWrite _ _ (.inr rfl)
  · apply h.data.keep h.bank.room
    intro q hit
    rw [mem,Crypto.X86_64.byteView_write64,Rows.addr,h.bank.sp]
    exact h.bank.room.localWrite _ 104#64 _ (by decide) q
      (fun bad => h.bank.room.space.scratch q ⟨bad,hit⟩)

theorem Site.back (h : Site c l v u p x i s) (sep : Separated c l v (stack u))
    {es : Log} (ran : Run h.child es)
    (canonical : X86.canonical (c.base + 876#64) = true) (rights : Grants c .back (result c s)) :
    Back c l v (stack u) p x (i+1) (result c s) := by
  have keep := h.saved ran
  exact ⟨(h.returned ran).1,h.installed sep,h.bank ran,h.progress,
    (congrArg BitVec.toNat keep.2).trans h.visit.cursor.idx,
    keep.1.2.2.2.2.2.2.2.trans h.visit.cursor.live,canonical,rights⟩

structure Done (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (s : Cpu) : Prop where
  pc : s.rip = c.base + 924#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x v.commitments.size (byteView s.mem)
  live : s.ms = none

theorem Cursor.done (h : Cursor c l v k p x i s) (endAt : i = v.commitments.size) (a : Test c s) :
    Done c l v k p x (tested s) := by
  subst i
  obtain ⟨keep,mem,pc,_⟩ := h.effect a
  rw [if_neg (Nat.lt_irrefl _)] at pc
  refine ⟨pc,Blocks.sameImage h.image mem,h.bank.transfer keep ?_,?_,keep.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.data

theorem Begin.done (h : Begin c l v k p x s) (zero : v.commitments.size = 0) :
    Done c l v k p x (branch s) := by
  obtain ⟨keep,mem,pc⟩ := h.gate.effect
  rw [if_pos zero] at pc
  exact ⟨pc,Blocks.sameImage h.gate.image mem,h.state.1,by rw [zero];exact h.state.2,keep.2.2.2.2.2.2.2.trans h.gate.live⟩

#print axioms Back.next
#print axioms Site.back
#print axioms Cursor.done
#print axioms Begin.done
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
