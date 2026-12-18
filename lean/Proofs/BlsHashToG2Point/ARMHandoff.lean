import Proofs.BlsHashToG2Point.ARMPacket
import Proofs.BlsHashToG2Point.ARMXmdResume
import Proofs.BlsHashToG2Point.ARMHeaderReplay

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

open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

variable {l : Layout} {top : BitVec 64} {c : Context}

structure HashImage (g : Grant l c top) (s : Arm64.State) : Prop where
  code : BlsXmd.ARM64.ReadyCode c s
  align : s.spAligned = true
  access : BlsXmd.ARM64.Access c.sc s.mem
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ p, (domainRegion c).Contains p → c.sc.shared p
  literal : Holds s.mem (domainRegion c).base oversizeDstPrefix

structure PreparedHash (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (s : Arm64.State) : Prop where
  setup : XmdState g msg dst (c.cpu s)
  code : BlsXmd.ARM64.ReadyCode c s
  work : s.readReg64 .x21 = l.work.base
  point : s.readReg64 .x22 = l.point
  link : s.readReg64 .lr = base + 80#64

variable {base : BitVec 64} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {s t : Arm64.State}


theorem encode_view {data : ByteArray} {a : Input l data} (h : a.Encoded s.mem) :
    a.Encoded (c.cpu s).mem :=
  ⟨(restricted_read64 c.sc s.mem _).trans h.size,
    (restricted_read64 c.sc s.mem _).trans h.offset,
    (restricted_read64 c.sc s.mem _).trans h.count,
    fun i => (restricted_read8 c.sc s.mem _).trans (h.bytes i)⟩

theorem in_view (h : XmdState g msg dst s) : XmdState g msg dst (c.cpu s) where
  pc := h.pc
  stack := h.stack
  live := h.live
  align := h.align
  access := ⟨fun p ok => restrict_byte_read ok (h.access.read p ok),
    fun p ok => restrict_byte_write ok (h.access.write p ok)⟩
  msgReg := h.msgReg
  dstReg := h.dstReg
  length := h.length
  work := h.work
  out := h.out
  packet := ⟨encode_view h.packet.message,encode_view h.packet.domain,
    (restricted_read64 c.sc s.mem _).trans h.packet.length,
    (restricted_read64 c.sc s.mem _).trans h.packet.capacity,
    (restricted_read64 c.sc s.mem _).trans h.packet.scratch⟩
  literalValid := h.literalValid
  literalHeld := h.literalHeld
  literal := fun i => (restricted_read8 c.sc s.mem _).trans (h.literal i)

theorem prepare_hash (h : HeaderFacts l msg dst t s) (ps : s.pc = base + 76#64)
    (stack : s.sp = top) (target : c.base = base + BitVec.ofInt 64 CallSite.xmd.delta)
    (live : s.status = .Running)
    (img : HashImage g (entered .xmd s)) :
    PreparedHash base g msg dst (entered .xmd s) := by
  have r := entered_effect .xmd base s ps
  refine ⟨in_view ?_,img.code,r.work.trans h.work,r.point.trans h.point,r.link⟩
  refine {
    pc := r.pc.trans target.symm
    stack := r.stack.trans stack
    live := r.live.trans live
    align := img.align
    access := img.access
    msgReg := r.first.trans h.msg
    dstReg := r.second.trans h.dst
    length := r.third.trans h.length
    work := h.scratch
    out := h.output
    packet := by rw [r.memory];exact h.packet
    literalValid := img.literalValid
    literalHeld := img.literalHeld
    literal := img.literal
  }

#print axioms encode_view
#print axioms in_view
#print axioms prepare_hash

end Crypto.BlsHashToG2Point.ARM64.Stages
