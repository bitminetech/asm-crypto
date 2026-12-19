import Proofs.BlsCoreVerifyPoint.ARMMove

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

theorem setup_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b) (c : Chunk)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    (same : (a.sp) = (b.sp)) :
    ∃ e : List InstructionObservation, e.length ≤ 7 ∧ LinkedExecution (imageAt base) s e (runDecoded c.setup s) ∧
      LinkedExecution (imageAt base) t e (runDecoded c.setup t) := by
  have left := setup_linked c s h.pc (p.image _ (h.effect p)) h.regs.live
  have right := setup_linked c t j.pc (q.image _ (j.effect q)) j.regs.live
  have eq : s.sp = t.sp := by rw [h.regs.stack,j.regs.stack];simp only [stack,Stack.body,same]
  rw [← eq,j.pc.trans h.pc.symm] at right
  refine ⟨_,?_,left,right⟩
  cases c <;> first | exact Nat.le_of_eq rfl | simp [Chunk.setup,startKey,startOne,startGenerator,setupEvents]

theorem body_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    {u v : State} (r : Placed l base c s u) (w : Placed l base c t v)
    (same : (a.sp) = (b.sp)) :
    ∃ e : List InstructionObservation, e.length ≤ 18 ∧ LinkedExecution (imageAt base) u e (block c u) ∧
      LinkedExecution (imageAt base) v e (block c v) := by
  have f := (r.progress h).effect p
  have g := (w.progress j).effect q
  have x := r.ready p m h
  have y := w.ready q n j
  have left := block_linked c u r.pc (p.image _ f) (r.progress h).regs.live x (r.copied p m h)
  have right := block_linked c v w.pc (q.image _ g) (w.progress j).regs.live y (w.copied q n j)
  have eq : v.sp = u.sp := by
    rw [(w.progress j).regs.stack,(r.progress h).regs.stack]
    simp only [stack,Stack.body,same]
  rw [w.pc.trans r.pc.symm,eq,w.input.trans r.input.symm,w.output.trans r.output.symm] at right
  refine ⟨_,?_,left,right⟩
  have len (i : Nat) (pc sp fromAddr toAddr : Address) :
      (pairEventsSeries i pc sp fromAddr toAddr).length = 2 * i := by
    induction i generalizing pc fromAddr toAddr with
    | zero => rfl
    | succ i ih =>
      rw [pairEventsSeries,List.length_append,ih]
      change 2 + _ = _
      omega
  rw [len]
  cases c <;> decide

theorem move_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b) (c : Chunk)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    (same : (a.sp) = (b.sp)) :
    ∃ e u v, List.length e ≤ 25 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e v ∧
      Moved l msg base a s u c ∧ Moved l msg base b t v c := by
  obtain ⟨_,ln,left,right⟩ := setup_pair p q c h j same
  have r := h.place c
  have w := j.place c
  obtain ⟨_,bn,i,k⟩ := body_pair p q m n h j r w same
  exact ⟨_,_,_,by rw [List.length_append];omega,left.append i,right.append k,r.moved p m h,w.moved q n j⟩

#print axioms setup_pair
#print axioms body_pair
#print axioms move_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
