import Proofs.KzgVerifyCellKzgProofBatch.X86Epilogue
import Proofs.KzgVerifyCellKzgProofBatch.X86VerdictFrame
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Crypto.X86_64
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {bindingImage : Crypto.Kzg.CellChallenge.X86_64.Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery bindingImage h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Crypto.BlsMillerLoop (Unchanged)
variable {rom : Rom} {a : Values} {powers front body zero : Events} {t w : Cpu}

open Combination (CommitmentPermit CommitmentsCombined)

open Crypto.Kzg.G1Lincomb.X86_64 (instructionBound)

variable {totals setup callLog domain : Events} {z : Cpu}

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

variable {events : Events} {m : Cpu}

open X86 (canonical)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (stackMemory locals)

structure SavedExit (u s : Cpu) : Prop where
  link : s.mem.readSize .q (u.regs.get .rsp) = (stackMemory .cell u).readSize .q (u.regs.get .rsp)
  slots : ∀ i : Fin 6, s.mem.readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))) = (stackMemory .cell u).readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

structure PublishedExit (l : Layout) (v : Input) (u s : Cpu) : Prop where
  value : s.regs.get .rax = 0
  answer : Finish.Answer l v s
  live : s.ms = none
  top : s.regs.get .rsp = u.regs.get .rsp + 8#64
  ret : s.rip = (stackMemory .cell u).readSize .q (u.regs.get .rsp)
  saved : ∀ i : Fin 6, s.regs.get (Crypto.X86_64.savedReg i) = (stackMemory .cell u).readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem Verdict.landing (r : Verdict j rom a events m) :
    m.regs.get .rsp + locals .cell = u.regs.get .rsp - 48#64 := by
  have arithmetic (sp : BitVec 64) : sp - 248#64 + 200#64 = sp - 48#64 := by bv_omega
  exact (congrArg (· + locals .cell) r.stackPost.1).trans (arithmetic _)

theorem Verdict.publish (r : Verdict j rom a events m) (d : PacketPlan j rom a)
    (ok : Values.Valid v p.rows.toArray ys.toArray ps.toArray a)
    (save : SavedExit u m) (entry : Entry l v u) :
    PublishedExit l v u (Epilogue.finish m) ∧ (Epilogue.finish m).mem = m.mem := by
  obtain ⟨pos,ans⟩ := r.answer d ok
  have back : m.regs.get .rsp + locals .cell + 48#64 = u.regs.get .rsp := by
    rw [r.landing]
    bv_omega
  have can : canonical (m.mem.readSize .q (m.regs.get .rsp + locals .cell + 48#64)) = true := by
    rw [back,save.link]
    exact entry.link
  obtain ⟨_,val,out,live,_,top,ret,mem,saved⟩ :=
    Finish.returned pos ans r.stackPost.2 can
  refine ⟨⟨val,out,live,top.trans ?_,ret.trans ?_,?_⟩,mem⟩
  · rw [r.landing]
    bv_omega
  · rw [back,save.link]
  · intro i
    refine (saved i).trans ?_
    rw [r.landing,save.slots]

#print axioms Verdict.landing
#print axioms Verdict.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
