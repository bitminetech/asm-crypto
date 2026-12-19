import Proofs.BlsCoreVerifyPoint.RISCVPublish
import Proofs.BlsCoreVerifyPoint.RISCVHashRoute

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

theorem generator_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : ToGenerator l msg base a s) (j : ToGenerator l msg base b t)
    (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ e u v, List.length e ≤ 232 ∧ Replay base s e u ∧ Replay base t e v ∧
      Published l msg base a u ∧ Published l msg base b v := by
  obtain ⟨e,u,v,i,hx,hy,r,w⟩ := move_pair p q m n .generator h.progress j.progress same
  obtain ⟨f,u',v',k,lft,rgt,x,y⟩ := move_pair p q m n .one r.progress w.progress same
  have left := Progress.header_path p x.progress
  have right := Progress.header_path q y.progress
  have len : (Wrapper.writeEvents true (base + BitVec.ofNat 64 (writeOffset true)) l.work.base).length = 2 := rfl
  exact ⟨_,_,_,by rw [List.length_append,List.length_append,len];omega,
    hx.append (lft.append left),hy.append (rgt.append right),h.publish p m r x,j.publish q n w y⟩

#print axioms generator_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
