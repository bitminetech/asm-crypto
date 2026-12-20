import Proofs.KzgVerifyBlobKzgProofBatch.ARMCopyReplay

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded canRead_write64)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open private pairCode copyPair pair_effect pair_other from Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptCopy

abbrev W := BitVec 64

structure Same (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  src : s.readReg64 .x9 = t.readReg64 .x9
  dst : s.readReg64 .x28 = t.readReg64 .x28

variable {s t : State} {g : W}

theorem pair_step (h : FixedCopyGrants g s) (i : Nat) (lt : i+1 < 6) :
    let k := BitVec.ofNat 64 (8 * i)
    decodedEvents (pairCode g k) s = pairLog s g k ∧
    runDecoded (pairCode g k) s = copyPair g s k ∧
    FixedCopyGrants g (copyPair g s k) := by
  have rd := h.read ⟨i,by omega⟩
  have wr := h.write ⟨i,by omega⟩
  have rd' := h.read ⟨i+1,lt⟩
  have wr' := h.write ⟨i+1,lt⟩
  simp only [Nat.mul_succ,BitVec.ofNat_add,← BitVec.add_assoc] at rd' wr'
  refine ⟨pair_log s g _ rd rd' wr wr',pair_effect g s _ rd rd' wr wr',?_,?_,?_⟩
  · intro j
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (h.read j))
  · intro j
    simp only [copyPair,Arm64.State.setPC,Arm64.State.writeReg64,Arm64.State.setMem,
      Crypto.ARM64.Imported.canWrite_write64]
    exact h.write j
  · exact h.separated

theorem Same.pair (eq : Same s t) (a : FixedCopyGrants g s) (b : FixedCopyGrants g t)
    (i : Nat) (lt : i+1 < 6) :
    let xs := pairCode g (BitVec.ofNat 64 (8 * i))
    let u := runDecoded xs s
    let v := runDecoded xs t
    decodedEvents xs s = decodedEvents xs t ∧ Same u v ∧ FixedCopyGrants g u ∧ FixedCopyGrants g v := by
  obtain ⟨ls,rs,gs⟩ := pair_step a i lt
  obtain ⟨lt,rt,gt⟩ := pair_step b i lt
  dsimp only
  rw [ls,lt,rs,rt]
  refine ⟨?_,⟨?_,eq.stack,eq.src,eq.dst⟩,gs,gt⟩
  · rw [pairLog,pairLog,eq.pc,eq.stack,eq.src,eq.dst]
  · exact congrArg (· + 8#64) eq.pc

theorem Start.trace {r : PointRow} {p : Placement} {base : W}
    (h : Start r p base s) (k : Start r p base t) (stack : s.sp = t.sp) :
    decodedEvents (copyFixed48 (skip r.proof)) s = decodedEvents (copyFixed48 (skip r.proof)) t := by
  have init : Same s t := ⟨h.pc.trans k.pc.symm,stack,h.src.trans k.src.symm,h.dst.trans k.dst.symm⟩
  obtain ⟨e₀,p₀,a,b⟩ := init.pair h.rights k.rights 0 (by decide)
  obtain ⟨e₁,p₁,c,d⟩ := p₀.pair a b 2 (by decide)
  have e₂ := (p₁.pair c d 4 (by decide)).1
  simp only [copyFixed48,decodedEvents_append]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) e₀ e₁) e₂

#print axioms pair_step
#print axioms Same.pair
#print axioms Start.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Copy
