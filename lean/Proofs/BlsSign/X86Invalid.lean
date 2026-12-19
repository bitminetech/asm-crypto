import Proofs.BlsSign.X86Choice
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)

theorem Entry.back_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (x : Exit a s) (y : Exit b t) (v : View l a s) (w : View l b t)
    (ps : s.rip = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok))
    (pt : t.rip = base + BitVec.ofNat 64 (Wrapper.returnOffset .ok))
    (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 15 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (execute finish s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e (execute finish t) := by
  have same : s.regs.get .rsp = t.regs.get .rsp := x.stack.trans
    ((congrArg (· - 88#64) stack).trans y.stack.symm)
  obtain ⟨e,i,j,n⟩ := Wrapper.profile_return_paired .ok fast s t ps pt
    (p.image _ v) (q.image _ w) p.code q.code x.live y.live x.canonical y.canonical
    same (p.grants x) (q.grants y)
  exact ⟨e,by omega,i,j⟩

theorem Decided.invalid_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (h : Decided l msg base a s) (k : Decided l msg base b t)
    (bad : accepted (inputKey l a) = false) (bad' : accepted (inputKey l b) = false)
    (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ u v e, List.length e ≤ 15 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e u ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e v ∧ Outcome l a u ∧ Outcome l b v := by
  obtain ⟨ps,x,z⟩ := h.reject p bad
  obtain ⟨pt,y,r⟩ := k.reject q bad'
  obtain ⟨e,n,i,j⟩ := p.back_pair q x y h.frame.view k.frame.view ps pt stack
  exact ⟨_,_,e,n,i,j,x.outcome z,y.outcome r⟩

#print axioms Entry.back_pair
#print axioms Decided.invalid_pair

end Crypto.BlsSign.X86_64.Stages
