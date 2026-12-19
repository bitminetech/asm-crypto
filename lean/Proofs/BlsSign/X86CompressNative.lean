import Proofs.BlsAggregate.X86Compress
import Proofs.BlsSign.X86MulPair
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000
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
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Double (readPoint)

structure CompressEffect (s t : Cpu) : Prop where
  bytes : outputBytes (byteView t.mem) (s.regs.get .rsi) = BlsG2Compress.reference (readPoint (byteView s.mem) (s.regs.get .rdi))
  access : Retained (byteView s.mem) (byteView t.mem)
  outside : ∀ p, ¬(⟨s.regs.get .rsi,96⟩ : Region).Contains p →
    ¬(stackRegion (s.regs.get .rsp) 1784).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  platform : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s

namespace Base
open Crypto.BlsG2Compress.X86_64 (Caller clip Serial affineTrace complete_pair affine_trace_same)

structure CompressRun (c : Caller base) (e : List Event) (t : Cpu) : Prop where
  path : ∃ mid core rest, Serial (clip c) mid t core rest ∧ e = affineTrace base c.cpu ++ core ++ rest
  effect : CompressEffect c.cpu t

theorem compression (c : Caller base) {core rest : List Event} (h : Serial (clip c) s t core rest) :
    CompressRun c (affineTrace base c.cpu ++ core ++ rest) t := by
  have z := h.result
  refine ⟨⟨s,core,rest,h,rfl⟩,?_,BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_,
    z.returns,z.stackValue,z.live,z.platform⟩
  · have val : outputBytes (byteView t.mem) (c.cpu.regs.get .rsi) =
        BlsG2Compress.reference (BlsG2Compress.X86_64.point c.cpu) := z.bytes
    rw [BlsAggregate.X86_64.compressedPoint] at val
    exact val
  · intro p o k
    have eq : t.mem.read p = c.cpu.mem.read p := h.unchanged p (not_or.mpr ⟨o,k⟩)
    change some (none,t.mem.read p) = some (none,c.cpu.mem.read p)
    rw [eq]

theorem compress_pair (c d : Caller base) (same : BlsG2Compress.X86_64.SamePublic c.cpu d.cpu) :
    ∃ s t e, List.length e ≤ BlsG2Compress.X86_64.instructionBound ∧ CompressRun c e s ∧ CompressRun d e t := by
  obtain ⟨_,_,s,t,core,rest,k,left,right⟩ := complete_pair (clip c) (clip d) same
  have eq : affineTrace base c.cpu = affineTrace base d.cpu := affine_trace_same (clip c) (clip d) same
  refine ⟨s,t,_,k,compression c left,?_⟩
  change CompressRun d (affineTrace base c.cpu ++ core ++ rest) t
  rw [eq]
  exact compression d right

#print axioms compression
#print axioms compress_pair
end Base

namespace Fast
open Crypto.BlsG2Compress.X86_64.ADX (Caller clip Serial affineTrace complete_pair affine_trace_same)

structure CompressRun (c : Caller base) (e : List Event) (t : Cpu) : Prop where
  path : ∃ mid core rest, Serial (clip c) mid t core rest ∧ e = affineTrace base c.cpu ++ core ++ rest
  effect : CompressEffect c.cpu t

theorem compression (c : Caller base) {core rest : List Event} (h : Serial (clip c) s t core rest) :
    CompressRun c (affineTrace base c.cpu ++ core ++ rest) t := by
  have z := h.result
  refine ⟨⟨s,core,rest,h,rfl⟩,?_,BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_,
    z.returns,z.stackValue,z.live,z.platform⟩
  · have val : outputBytes (byteView t.mem) (c.cpu.regs.get .rsi) =
        BlsG2Compress.reference (BlsG2Compress.X86_64.point c.cpu) := z.bytes
    rw [BlsAggregate.X86_64.compressedPoint] at val
    exact val
  · intro p o k
    have eq : t.mem.read p = c.cpu.mem.read p := h.unchanged p (not_or.mpr ⟨o,k⟩)
    change some (none,t.mem.read p) = some (none,c.cpu.mem.read p)
    rw [eq]

theorem compress_pair (c d : Caller base) (same : BlsG2Compress.X86_64.ADX.SamePublic c.cpu d.cpu) :
    ∃ s t e, List.length e ≤ BlsG2Compress.X86_64.ADX.instructionBound ∧ CompressRun c e s ∧ CompressRun d e t := by
  obtain ⟨_,_,s,t,core,rest,k,left,right⟩ := complete_pair (clip c) (clip d) same
  have eq : affineTrace base c.cpu = affineTrace base d.cpu := affine_trace_same (clip c) (clip d) same
  refine ⟨s,t,_,k,compression c left,?_⟩
  change CompressRun d (affineTrace base c.cpu ++ core ++ rest) t
  rw [eq]
  exact compression d right

#print axioms compression
#print axioms compress_pair
end Fast

end Crypto.BlsSign.X86_64.Stages
