import Proofs.BlsFastVerify.ARMSumRun
import Proofs.BlsSkToPk.ARMCompress

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

theorem ToEncode.same (h : ToEncode l msg base a s t)
    (j : ToEncode l msg base b u w) (sp : stack a = stack b) : BlsG1Compress.ARM64.SamePublic t w := by
  have x := h.sent.landed
  have y := j.sent.landed
  rw [← sp] at y
  obtain ⟨i,o⟩ := x.actual
  obtain ⟨i',o'⟩ := y.actual
  exact ⟨x.sp.trans y.sp.symm,i.trans i'.symm,o.trans o'.symm,x.link.trans y.link.symm⟩

def encodeLimit := 1087 + Crypto.BlsG1Affine.ARM64.instructionBound
structure EncodeTrace (base : Address) (s : State) (e : List InstructionObservation) (t : State) : Prop where
  run : LinkedExecution (BlsG1Compress.ARM64.imageAt (base + BitVec.ofInt 64 CallSite.compress.delta)) s e t
  platform : BlsG1Compress.ARM64.Platform s t
abbrev EncodeSite (base : Address) := BlsG1Compress.ARM64.FastVerifySite (base + BitVec.ofInt 64 CallSite.compress.delta)

theorem ToEncode.run_pair (h : ToEncode l msg base a s t)
    (j : ToEncode l msg base b u w)
    (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (left : EncodeSite base t) (other : EncodeSite base w)
    (sp : stack a = stack b) :
    ∃ e x y, List.length e ≤ encodeLimit ∧
      EncodeTrace base t e x ∧ EncodeTrace base w e y ∧
      AtCore l msg base a x ∧ AtCore l msg base b y := by

  obtain ⟨x,y,e,n,a1,b1,r,t1⟩ := BlsSkToPk.ARM64.compression_pair
    (h.caller p left) (j.caller q other) (h.same j sp)
  exact ⟨e,x,y,n,⟨a1,BlsG1Compress.ARM64.platform_of_abi r.abi⟩,
    ⟨b1,BlsG1Compress.ARM64.platform_of_abi t1.abi⟩,
    h.next p (h.sent.landed.written r)
      (h.sent.landed.compression_frame (linked_retained a1) r.outside) (h.sent.landed.compressed r),
    j.next q (j.sent.landed.written t1)
      (j.sent.landed.compression_frame (linked_retained b1) t1.outside) (j.sent.landed.compressed t1)⟩

#print axioms ToEncode.same
#print axioms ToEncode.run_pair

end Crypto.BlsFastVerify.ARM64.Stages
