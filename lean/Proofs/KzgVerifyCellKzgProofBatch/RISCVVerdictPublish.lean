import Proofs.KzgVerifyCellKzgProofBatch.RISCVEpilogue
import Proofs.KzgVerifyCellKzgProofBatch.RISCVVerdictFrame
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List (List Crypto.RISCV64.Access)} {out : (CPU × Crypto.RISCV64.SailPort.Machine)}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : CPU}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.RISCV64 (instructionBound)

variable {totals setup callLog domain : Events} {z : CPU}

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {events : BlsPairingCheck.RISCV64.Trace} {m : CPU}

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute frameSlotAddress savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory locals)

structure SavedExit (u s : CPU) : Prop where
  link : s.mem.read64 (u.reg 2 - 112#64) = (stackMemory u).read64 (u.reg 2 - 112#64)
  slots : ∀ i ∈ frameSlots, s.mem.read64 (reservedStack u (locals .cell) + savedOffset (locals .cell) i) = (stackMemory u).read64 (reservedStack u (locals .cell) + savedOffset (locals .cell) i)

structure PublishedExit (l : Layout) (v : Input) (u s : CPU) : Prop where
  value : s.reg 10 = 0
  answer : Finish.Answer l v s
  top : s.reg 2 = u.reg 2
  ret : s.pc = (stackMemory u).read64 (u.reg 2 - 112#64) &&& ~~~(1#64)
  saved : ∀ i ∈ frameSlots, s.reg i.register = (stackMemory u).read64 (reservedStack u (locals .cell) + savedOffset (locals .cell) i)

theorem Verdict.landing (r : Verdict j rom a events m) :
    m.reg 2 = u.reg 2 - 112#64 := by
  have arithmetic (sp : BitVec 64) : sp - 288#64 + 176#64 = sp - 112#64 := by bv_omega
  exact r.stackPost.trans (arithmetic _)

theorem Verdict.publish (r : Verdict j rom a events m) (d : PacketPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (save : SavedExit u m) :
    PublishedExit l v u (Epilogue.finish m) ∧ (Epilogue.finish m).mem = m.mem := by
  obtain ⟨pos,ans⟩ := r.answer d ok
  obtain ⟨_,val,out,top,ret,mem,saved⟩ :=
    Finish.returned pos ans
  refine ⟨⟨val,out,top.trans ?_,ret.trans ?_,?_⟩,mem⟩
  · rw [r.landing]
    bv_omega
  · rw [r.landing,save.link]
  · intro i hit
    refine (saved i hit).trans ?_
    rw [← save.slots i hit]
    apply congrArg m.mem.read64
    have arithmetic (sp off : BitVec 64) : sp - 112#64 + off = sp - 288#64 + (176#64 + off) := by bv_omega
    unfold frameSlotAddress
    rw [show m.reg 2#5 = u.reg 2 - 112#64 from r.landing]
    simp only [savedOffset, Nat.zero_add, BitVec.ofNat_add]
    exact arithmetic _ _

#print axioms Verdict.landing
#print axioms Verdict.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge.Delivery
