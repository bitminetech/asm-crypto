import Proofs.BlsCoreVerifyPoint.RISCVMove

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

theorem setup_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b) (c : Chunk)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    (_same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e : List (List Access), e.length ≤ 7 ∧ Replay base s e (execute c.setup s) ∧
      Replay base t e (execute c.setup t) := by
  exact setup_paired c s t h.pc j.pc (p.image _ (h.effect p)) (q.image _ (j.effect q))
    (p.code _ (h.effect p)) (q.code _ (j.effect q))

theorem body_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    {u v : CPU} (r : Placed l base c s u) (w : Placed l base c t v)
    (_same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e : List (List Access), e.length ≤ 108 ∧ Replay base u e (block c u) ∧
      Replay base v e (block c v) := by
  have f := (r.progress h).effect p
  have g := (w.progress j).effect q
  have x := r.ready p m h
  have y := w.ready q n j
  have left := block_linked c u r.pc (p.image _ f) (p.code _ f) r.count x c.words le_rfl
  have right := block_linked c v w.pc (q.image _ g) (q.code _ g) w.count y c.words le_rfl
  rw [block_public c v u w.count r.count (w.pc.trans r.pc.symm) (w.input.trans r.input.symm)
    (w.output.trans r.output.symm) _ le_rfl] at right
  refine ⟨_,?_,left,right⟩
  rw [cycle_length]
  cases c <;> decide

theorem move_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b) (c : Chunk)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e u v, List.length e ≤ 115 ∧ Replay base s e u ∧ Replay base t e v ∧
      Moved l msg base a s u c ∧ Moved l msg base b t v c := by
  obtain ⟨_,ln,left,right⟩ := setup_pair p q c h j same
  have r := h.place c
  have w := j.place c
  obtain ⟨_,bn,i,k⟩ := body_pair p q m n h j r w same
  exact ⟨_,_,_,by rw [List.length_append];omega,left.append i,right.append k,r.moved p m h,w.moved q n j⟩

#print axioms setup_pair
#print axioms body_pair
#print axioms move_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
