import Proofs.BlsSign.ARMNativeParser
import Proofs.BlsSign.ARMShort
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

structure Front (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (a : State) : Prop where
  entry : Entry l msg dst base a
  installed : Installed base (launch a)

theorem Front.launched (x : Front l msg dst base a) : Launched l msg base a (launch a) :=
  x.entry.at_parser

theorem Front.begin_pair (x : Front l msg dst base a) (y : Front l msg dst base b)
    (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 25 ∧ LinkedExecution (imageAt base) a e (launch a) ∧
      LinkedExecution (imageAt base) b e (launch b) := by
  have p := x.entry
  have q := y.entry
  have left := Wrapper.capture_linked a p.pc p.live (p.image _ (.refl _)) p.aligned p.frame p.save
  have right := Wrapper.capture_linked b q.pc q.live (q.image _ (.refl _)) q.aligned q.frame q.save
  have u := p.capture
  have v := q.capture
  rw [stack] at left
  have len : (Wrapper.captureEvents base (b.sp)).length = 12 := rfl
  have ps : (start a).pc = base+48#64 := by rw [u.pc,p.pc]
  have pt : (start b).pc = base+48#64 := by rw [v.pc,q.pc]
  have same : (start a).sp = (start b).sp := by rw [u.stack,v.stack,stack]
  obtain ⟨f,n,i,j⟩ := invoke_paired .secret ps pt (u.live.trans p.live) (v.live.trans q.live)
    same (p.image _ p.saved) (q.image _ q.saved)
  exact ⟨_,by rw [List.length_append,len];omega,left.append i,right.append j⟩

#print axioms Front.launched
#print axioms Front.begin_pair

end Crypto.BlsSign.ARM64.Stages
