import Proofs.BlsSign.ARMFront
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)

inductive Prefix (base : Address) : State → List InstructionObservation → State → Prop where
  | run {a s t e f} (front : LinkedExecution (imageAt base) a e s)
      (parser : Native base s f t) : Prefix base a (e ++ f) t

theorem Front.parsed_pair (x : Front l msg dst base a) (y : Front l msg dst base b)
    (stack : a.sp = b.sp)
    (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ s t e, List.length e ≤ 148 ∧ Prefix base a e s ∧ Prefix base b e t ∧
      Parsed l msg base a s ∧ Parsed l msg base b t := by
  obtain ⟨e,len,left,right⟩ := x.begin_pair y stack
  have v := x.entry.inputs.room
  have w := y.entry.inputs.room
  obtain ⟨i,p⟩ := x.installed.run v x.launched
  obtain ⟨j,q⟩ := y.installed.run w y.launched
  have events : parserEvents base l a = parserEvents base l b := by
    rw [parserEvents,parserEvents,ok,stack]
  rw [events] at i
  have n := i.length
  exact ⟨_,_,_,by rw [List.length_append];omega,.run left i,.run right j,p,q⟩

#print axioms Front.parsed_pair

end Crypto.BlsSign.ARM64.Stages
