import Proofs.BlsSign.X86Prefix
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

inductive Choice (base : Address) (fast : Bool) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | run {a s t e f} (prefixRun : Prefix base fast auth a e s)
      (branch : LinkedReplay (profileWrapperFamily fast base) auth s f t) : Choice base fast auth a (e ++ f) t

theorem Front.decided_pair (x : Front l msg dst base fast ra a) (y : Front l msg dst base fast rb b)
    (stack : a.regs.get .rsp = b.regs.get .rsp)
    (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ s t e, List.length e ≤ 150 ∧ Choice base fast ra a e s ∧ Choice base fast rb b e t ∧
      Decided l msg base a s ∧ Decided l msg base b t := by
  obtain ⟨s,t,e,len,left,right,h,k⟩ := x.parsed_pair y stack ok
  have p := x.entry
  have q := y.entry
  obtain ⟨f,i,j,_,_,n⟩ := status_paired fast false s t h.pc k.pc h.frame.live k.frame.live
    (p.image _ h.frame.view) (q.image _ k.frame.view) p.code q.code p.failed
  exact ⟨_,_,_,by rw [List.length_append,n];omega,.run left i,.run right j,
    h.decide_key p.failed,k.decide_key q.failed⟩

#print axioms Front.decided_pair

end Crypto.BlsSign.X86_64.Stages
