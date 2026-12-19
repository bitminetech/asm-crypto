import Proofs.BlsSign.ARMEncEntry
import Proofs.BlsSign.ARMSmall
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

structure Signed (l : Layout) (base : Address) (fast : Bool) (a s : State) : Prop where
  exit : Exit fast a s
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .ok)
  answer : Answer l (inputKey l a) (a.sp) 3136 a.mem s.mem 0#64

theorem Signed.view (h : Signed l base fast a s) : View l a s :=
  ⟨h.answer.access,h.answer.frame⟩

theorem Signed.reported (h : Signed l base fast a s) :
    Exit fast a (report .ok s) ∧ Output l a (report .ok s) := by
  have x := h.exit
  constructor
  · exact ⟨x.valid,x.stack,x.saved,x.aligned,x.live,x.read,x.platform,x.vectors,x.scalar,
      x.fpsr,x.threadPointer⟩
  · exact h.answer

theorem Signed.paired (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (v : Signed l base fast a s) (w : Signed l base fast b t)
    (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ u v e, List.length e ≤ 16 ∧ LinkedExecution (imageAt base) s e u ∧
      LinkedExecution (imageAt base) t e v ∧ Outcome l fast a u ∧ Outcome l fast b v := by
  obtain ⟨x,z⟩ := v.reported
  obtain ⟨y,r⟩ := w.reported
  have same : s.sp = t.sp :=
    v.exit.stack.trans ((congrArg (· - 128#64) stack).trans w.exit.stack.symm)
  have i := report_return .ok v.pc (p.image _ v.view) x
  have j := report_return .ok w.pc (q.image _ w.view) y
  rw [same,link] at i
  exact ⟨_,_,_,by change 9 ≤ 16;decide,i,j,x.outcome z,y.outcome r⟩

#print axioms Signed.view
#print axioms Signed.reported
#print axioms Signed.paired

end Crypto.BlsSign.ARM64.Stages
