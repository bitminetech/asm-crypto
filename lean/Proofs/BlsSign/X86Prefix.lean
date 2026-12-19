import Proofs.BlsSign.X86Front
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

inductive Prefix (base : Address) (fast : Bool) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | run {a s t e f} (front : LinkedReplay (profileWrapperFamily fast base) auth a e s)
      (parser : Native fast base auth s f t) : Prefix base fast auth a (e ++ f) t

theorem Front.parsed_pair (x : Front l msg dst base fast ra a) (y : Front l msg dst base fast rb b)
    (stack : a.regs.get .rsp = b.regs.get .rsp)
    (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ s t e, List.length e ≤ 148 ∧ Prefix base fast ra a e s ∧ Prefix base fast rb b e t ∧
      Parsed l msg base a s ∧ Parsed l msg base b t := by
  obtain ⟨e,len,left,right⟩ := x.begin_pair y stack
  have v := x.entry.inputs.room
  have w := y.entry.inputs.room
  obtain ⟨i,p⟩ := x.installed.run v x.launched
  obtain ⟨j,q⟩ := y.installed.run w y.launched
  have events : parserEvents fast base l a = parserEvents fast base l b := by
    rw [parserEvents,parserEvents,ok,stack]
  rw [events] at i
  have n := i.length
  exact ⟨_,_,_,by rw [List.length_append];omega,.run left i,.run right j,p,q⟩

#print axioms Front.parsed_pair

end Crypto.BlsSign.X86_64.Stages
