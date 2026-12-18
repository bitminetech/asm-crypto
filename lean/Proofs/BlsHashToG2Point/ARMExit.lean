import Proofs.BlsHashToG2Point.ARMBody

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.BlsXmd.ARM64 (vector_registers)

structure Exit (l : Layout) (base : BitVec 64) (c : Context) (top : BitVec 64)
    (a s : Arm64.State) : Prop where
  pc : s.pc = base + 220#64
  stack : s.sp = top
  ready : ReadyToBranch base s
  frame : Footprint l (a.sp) 3008 a.mem s.mem (if s.readReg64 .x0 = 0#64 then .success else .failure)
  saved : Same (captured a).mem s.mem (stackRegion (a.sp) 96)
  answer : Answer l s.mem (s.readReg64 .x0)
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : PreservedVectors a s
  scalar : c.image.fast = false → s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

theorem Body.exit (h : Body base g msg dst a e s) (p : Initial base g msg dst a) :
    Exit l base c top a s := by
  cases h with
  | run _ x y _ z =>
    have frame := expansion_frame y p.hashFrame
    have loaded := p.continueWith x y
    have live := loaded.ready z.frame z.live
    have all := Footprint.join (save := 96) (d := 2912) p.inputs.room p.topEq x.frame (frame.compose z.frame)
    have saved := Footprint.after_header (save := 96) (d := 2912) p.inputs.room p.topEq
      (x.saved.compose (frame.compose z.frame))
    have abi := y.result.abi
    refine ⟨z.pc,z.stack,live,all,saved,z.answer,?_,?_,?_,?_,?_⟩
    · exact z.platform.trans ((congrFun abi.nonvolatile 0).trans x.platform)
    · exact (vector_registers z.vectors).trans (abi.vectors.trans (vector_registers x.vectors))
    · exact fun plain => z.vectors.trans ((abi.scalar plain).trans x.vectors)
    · exact z.fpsr.trans (abi.fpsr.trans x.fpsr)
    · exact z.threadPointer.trans (abi.threadPointer.trans x.threadPointer)

theorem Exit.failure (h : Exit l base c top a s) (p : Initial base g msg dst a)
    (separate : l.work.Disjoint (BlsG2Double.pointRegion l.point)) (nonzero : s.readReg64 .x0 ≠ 0#64) :
    Same a.mem s.mem (BlsG2Double.pointRegion l.point) := by
  have frame := h.frame
  rw [if_neg nonzero] at frame
  exact frame.no_commit p.inputs.room separate

#print axioms Body.exit
#print axioms Exit.failure

end Crypto.BlsHashToG2Point.ARM64.Stages
