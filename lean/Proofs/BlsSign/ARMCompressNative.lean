import Proofs.BlsAggregate.ARMCompress
import Proofs.BlsSign.ARMMulPair
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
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
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Double (readPoint)

structure CompressEffect (s t : State) : Prop where
  bytes : outputBytes t.mem (s.readReg64 .x1) = BlsG2Compress.reference (readPoint s.mem (s.readReg64 .x0))
  access : Retained s.mem t.mem
  outside : ∀ p, ¬(⟨s.readReg64 .x1,96⟩ : Region).Contains p →
    ¬(stackRegion (s.sp) 1856).Contains p → t.mem.cells p = s.mem.cells p
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  platform : BlsG2Compress.ARM64.Platform s t

open Crypto.BlsG2Compress.ARM64 (Caller clip scope point_view SerialResult completed_pair
  platform_of_view platform_of_abi)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)

structure CompressRun (base : Address) (s : State) (e : List InstructionObservation) (t : State) : Prop where
  path : LinkedExecution (BlsG2Compress.ARM64.imageAt base) s e t
  effect : CompressEffect s t

def compressBound := 2179 + BlsG2Affine.ARM64.instructionBound

theorem compression (c : Caller base) {e : List InstructionObservation}
    (path : LinkedExecution (BlsG2Compress.ARM64.imageAt base) (clip c).cpu e t)
    (h : SerialResult base (clip c).cpu t) : ∃ u, CompressRun base c.cpu e u := by
  let sc := scope base c.cpu
  obtain ⟨u,run,eq,frame⟩ := restore_linked_path (scope := sc) path c.cpu rfl
  rw [eq] at h
  change SerialResult base (view sc c.cpu) (view sc u) at h
  refine ⟨u,run,?_,BlsHashToG2Point.ARM64.Stages.linked_retained run,
    fun p o k => frame p (not_or.mpr ⟨o,k⟩),h.returns,h.abi.stack,h.live,?_⟩
  · have val : outputBytes u.mem (BlsG2Compress.ARM64.output c.cpu).base =
        BlsG2Compress.reference (BlsG2Compress.ARM64.point c.cpu) := by
      simpa only [BlsG2Compress.ARM64.output,view_reg,outputBytes,view_mem,restricted_read8,point_view] using h.value
    rw [BlsAggregate.ARM64.compressedPoint] at val
    exact val
  · exact platform_of_view (s := c.cpu) (t := u) sc (platform_of_abi h.abi)

theorem compress_pair (c d : Caller base) (same : BlsG2Compress.ARM64.SamePublic c.cpu d.cpu) :
    ∃ s t e, List.length e ≤ compressBound ∧ CompressRun base c.cpu e s ∧ CompressRun base d.cpu e t := by
  obtain ⟨_,_,e,k,left,right,x,y⟩ := completed_pair (clip c) (clip d)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨s,i⟩ := compression c left x
  obtain ⟨t,j⟩ := compression d right y
  exact ⟨s,t,e,k,i,j⟩

#print axioms compression
#print axioms compress_pair

end Crypto.BlsSign.ARM64.Stages
