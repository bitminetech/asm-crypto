import Proofs.BlsSign.ARMPrefix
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

inductive Choice (base : Address) : State → List InstructionObservation → State → Prop where
  | run {a s t e f} (prefixRun : Prefix base a e s)
      (branch : LinkedExecution (imageAt base) s f t) : Choice base a (e ++ f) t

theorem Front.decided_pair (x : Front l msg dst base a) (y : Front l msg dst base b)
    (stack : a.sp = b.sp)
    (ok : accepted (inputKey l a) = accepted (inputKey l b)) :
    ∃ s t e, List.length e ≤ 150 ∧ Choice base a e s ∧ Choice base b e t ∧
      Decided l msg base a s ∧ Decided l msg base b t := by
  obtain ⟨s,t,e,len,left,right,h,k⟩ := x.parsed_pair y stack ok
  have p := x.entry
  have q := y.entry
  have i := status_replay (base := base) false (accepted (inputKey l a)) s h.pc h.status
    (p.image _ h.frame.view) h.frame.live
  have j := status_replay (base := base) false (accepted (inputKey l b)) t k.pc k.status
    (q.image _ k.frame.view) k.frame.live
  have eq : branchEvents base s.sp false (accepted (inputKey l a)) =
      branchEvents base t.sp false (accepted (inputKey l b)) := by
    rw [h.frame.stack,k.frame.stack,stack,ok]
  rw [eq] at i
  exact ⟨_,_,_,by rw [List.length_append];change e.length + 1 ≤ 150;omega,
    .run left i,.run right j,h.decide_key,k.decide_key⟩

#print axioms Front.decided_pair

end Crypto.BlsSign.ARM64.Stages
