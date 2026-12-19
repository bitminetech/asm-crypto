import Proofs.BlsAggregate.RISCVCompress
import Proofs.BlsSign.RISCVMulPair
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Double (readPoint)

structure CompressEffect (s t : CPU) : Prop where
  bytes : outputBytes t.mem (s.reg 11#5) = BlsG2Compress.reference (readPoint s.mem (s.reg 10#5))
  access : Retained s.mem t.mem
  outside : ∀ p, ¬(⟨s.reg 11#5,96⟩ : Region).Contains p →
    ¬(stackRegion (s.reg 2) 1968).Contains p → t.mem.cells p = s.mem.cells p
  pc : t.pc = s.reg 1#5
  stack : t.reg 2 = s.reg 2
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

open Crypto.BlsG2Compress.RISCV64 (Caller clip scope Native StrongResult)
open Crypto.BlsAggregate.RISCV64 (Run restore_walk compress_walk compressedPoint)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64 restricted_read8)

structure CompressRun (base : Address) (s : CPU) (e : List (List Access)) (t : CPU) : Prop where
  path : Run s e t
  native : ∃ c : Caller base, c.cpu = s ∧ ∃ u, BlsG2Compress.RISCV64.Native (clip c) (clip c).cpu e u ∧ t.pc = u.pc
  effect : CompressEffect s t

def compressBound := BlsG2Compress.RISCV64.instructionBound

theorem compression (c : Caller base) {e : List (List Access)}
    (path : BlsG2Compress.RISCV64.Native (clip c) (clip c).cpu e t) (h : StrongResult (clip c) t) :
    ∃ u, CompressRun base c.cpu e u := by
  let sc := scope base c.cpu
  obtain ⟨u,walk,eq,frame⟩ := restore_walk (compress_walk path) (sc := sc) (full := c.cpu) rfl
  have pc : u.pc = t.pc := by rw [eq];rfl
  rw [eq] at h
  have run : Run c.cpu e u := ⟨walk,h.fixed⟩
  refine ⟨u,run,⟨c,rfl,t,path,pc⟩,?_,⟨run.stable.permissions,run.stable.keeps_read⟩,
    fun p o k => frame p (not_or.mpr ⟨o,k⟩),h.pc,h.stack,
    run.fixed _ (by decide),run.fixed _ (by decide)⟩
  have val := h.bytes
  change outputBytes (view sc u).mem (c.cpu.reg 11#5) =
    BlsG2Compress.reference (BlsG2Compress.RISCV64.point (view sc c.cpu)) at val
  rw [compressedPoint] at val
  change outputBytes u.mem (c.cpu.reg 11#5) = BlsG2Compress.reference (readPoint c.cpu.mem ((view sc c.cpu).reg 10#5))
  simpa only [outputBytes,readPoint,Crypto.BlsFp6Neg.readFp2,Crypto.BlsFpNeg.ARM64.readWords,
    view_mem,restricted_read64,restricted_read8] using val

theorem compress_pair (c d : Caller base) (same : BlsG2Compress.RISCV64.SamePublic c.cpu d.cpu) :
    ∃ s t e, List.length e ≤ compressBound ∧ CompressRun base c.cpu e s ∧ CompressRun base d.cpu e t := by
  obtain ⟨_,_,e,k,left,right,x,y⟩ := BlsG2Compress.RISCV64.pair_with_frame (clip c) (clip d)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨s,i⟩ := compression c left x
  obtain ⟨t,j⟩ := compression d right y
  exact ⟨s,t,e,k,i,j⟩

#print axioms compression
#print axioms compress_pair

end Crypto.BlsSign.RISCV64.Stages
