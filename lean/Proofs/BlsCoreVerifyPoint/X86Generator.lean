import Proofs.BlsCoreVerifyPoint.X86Publish
import Proofs.BlsCoreVerifyPoint.X86HashRoute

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

theorem generator_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (m : Materials l base auth a) (n : Materials l base right b)
    (h : ToGenerator l msg base a s) (j : ToGenerator l msg base b t)
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ e u v, List.length e ≤ 159 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e u ∧ LinkedReplay (profileWrapperFamily fast base) right t e v ∧
      Published l msg base a u ∧ Published l msg base b v := by
  obtain ⟨e,u,v,i,hx,hy,r,w⟩ := move_pair p q m n .generator h.progress j.progress same
  obtain ⟨f,u',v',k,lft,rgt,x,y⟩ := move_pair p q m n .one r.progress w.progress same
  have left := Progress.header_path p x.progress
  have right := Progress.header_path q y.progress
  have len : (Wrapper.writeEvents true (base + BitVec.ofNat 64 (writeOffset true)) l.work.base).length = 1 := rfl
  exact ⟨_,_,_,by rw [List.length_append,List.length_append,len];omega,
    hx.append (lft.append left),hy.append (rgt.append right),h.publish p m r x,j.publish q n w y⟩

#print axioms generator_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
