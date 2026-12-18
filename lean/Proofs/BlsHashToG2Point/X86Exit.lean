import Proofs.BlsHashToG2Point.X86Body

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.X86_64.SHA (stablePlatform)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}

open Crypto.BlsXmd.ARM64 (Same)

structure Exit (l : Layout) (base : BitVec 64) (auth : Authority) (c : Context) (top : BitVec 64)
    (a s : Cpu) : Prop where
  pc : s.rip = base + 278#64
  stack : s.regs.get .rsp = top
  ready : ReadyToBranch hasADX base auth s
  frame : Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) (if s.regs.get .rax = 0#64 then .success else .failure)
  saved : Same (byteView (Crypto.ChaCha20.X86_64.execute X86_64.capture a).mem) (byteView s.mem) (stackRegion (a.regs.get .rsp) 56)
  answer : Answer l (byteView s.mem) (s.regs.get .rax)
  platform : stablePlatform s = stablePlatform a

theorem Body.exit (h : Body base auth g msg dst a e s) (p : Initial base auth g msg dst a) :
    Exit l base auth c top a s := by
  cases h with
  | run _ x y _ z =>
    have frame := expansion_frame y p.hashFrame
    have loaded := p.continueWith x y
    have live := loaded.ready z.frame z.live
    have all := Footprint.join (save := 56) (d := 2752) p.inputs.room p.topEq x.frame (frame.compose z.frame)
    have saved := Footprint.after_header (save := 56) (d := 2752) p.inputs.room p.topEq
      (x.saved.compose (frame.compose z.frame))
    refine ⟨z.pc,z.stack,live,all,saved,z.answer,?_⟩
    · exact (BlsXmd.X86_64.stable_of_platform z.platform).trans (y.path.platform.trans x.platform)

theorem Exit.failure (h : Exit l base auth c top a s) (p : Initial base auth g msg dst a)
    (separate : l.work.Disjoint (BlsG2Double.pointRegion l.point)) (nonzero : s.regs.get .rax ≠ 0#64) :
    Same (byteView a.mem) (byteView s.mem) (BlsG2Double.pointRegion l.point) := by
  have frame := h.frame
  rw [if_neg nonzero] at frame
  exact frame.no_commit p.inputs.room separate

#print axioms Body.exit
#print axioms Exit.failure

end Crypto.BlsHashToG2Point.X86_64.Stages
