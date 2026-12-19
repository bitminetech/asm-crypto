import Proofs.BlsG1Mul.X86BoundaryReplay
import Proofs.BlsCoreVerifyPoint.X86Move

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

theorem setup_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b) (c : Chunk)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    (_same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e : List Event, e.length ≤ 7 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (execute c.setup s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (execute c.setup t) := by
  obtain ⟨e,left,right,n⟩ := setup_paired c h.pc j.pc h.regs.live j.regs.live
    (p.image _ (h.effect p)) (q.image _ (j.effect q)) p.code q.code
  exact ⟨_,n.le.trans (by cases c <;> decide),left,right⟩

theorem body_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (m : Materials l base auth a) (n : Materials l base right b)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    {u v : Cpu} (r : Placed l base c s u) (w : Placed l base c t v)
    (_same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e : List Event, e.length ≤ 72 ∧ LinkedReplay (profileWrapperFamily fast base) auth u e (block c u) ∧
      LinkedReplay (profileWrapperFamily fast base) right v e (block c v) := by
  have f := (r.progress h).effect p
  have g := (w.progress j).effect q
  have x := r.ready p m h
  have y := w.ready q n j
  have left := block_linked c u r.pc (p.image _ f) p.code x
  have right := block_linked c v w.pc (q.image _ g) q.code y
  rw [block_public c y x (w.pc.trans r.pc.symm) (w.input.trans r.input.symm)
    (w.output.trans r.output.symm)] at right
  refine ⟨_,?_,left,right⟩
  rw [BlsG1Mul.Standard.X86_64.parent_trace_length]
  cases c <;> decide

theorem move_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (m : Materials l base auth a) (n : Materials l base right b) (c : Chunk)
    (h : Progress l msg base a s c.start) (j : Progress l msg base b t c.start)
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e u v, List.length e ≤ 79 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e u ∧ LinkedReplay (profileWrapperFamily fast base) right t e v ∧
      Moved l msg base a s u c ∧ Moved l msg base b t v c := by
  obtain ⟨_,ln,left,right⟩ := setup_pair p q c h j same
  have r := h.place c
  have w := j.place c
  obtain ⟨_,bn,i,k⟩ := body_pair p q m n h j r w same
  exact ⟨_,_,_,by rw [List.length_append];omega,left.append i,right.append k,r.moved p m h,w.moved q n j⟩

#print axioms setup_pair
#print axioms body_pair
#print axioms move_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
