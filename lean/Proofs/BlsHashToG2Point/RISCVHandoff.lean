import Proofs.BlsHashToG2Point.RISCVPacket
import Proofs.BlsHashToG2Point.RISCVXmdResume
import Proofs.BlsHashToG2Point.RISCVHeaderReplay

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.RISCV64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

variable {l : Layout} {top : BitVec 64} {c : Context}

structure HashImage (g : Grant l c top) (s : CPU) : Prop where
  code : BlsXmd.RISCV64.ReadyCode c s
  held : ∀ q, g.plan.save.Contains q → c.sc.exclusive q
  link : (s.reg 1#5).toNat % 2 = 0
  access : BlsXmd.ARM64.Access c.sc s.mem
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ p, (domainRegion c).Contains p → c.sc.shared p
  literal : Holds s.mem (domainRegion c).base oversizeDstPrefix
  literalAligned : (domainRegion c).base.toNat % 8 = 0

structure PreparedHash (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (s : CPU) : Prop where
  setup : XmdState g msg dst (c.cpu s)
  code : BlsXmd.RISCV64.ReadyCode c s
  work : s.reg 19 = l.work.base
  point : s.reg 20 = l.point
  link : s.reg 1 = base + 78#64

variable {base : BitVec 64} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {s t : CPU}


theorem encode_view {data : ByteArray} {a : Input l data} (h : a.Encoded s.mem) :
    a.Encoded (c.cpu s).mem :=
  ⟨(restricted_read64 c.sc s.mem _).trans h.size,
    (restricted_read64 c.sc s.mem _).trans h.offset,
    (restricted_read64 c.sc s.mem _).trans h.count,
    fun i => (restricted_read8 c.sc s.mem _).trans (h.bytes i)⟩

theorem in_view (h : XmdState g msg dst s) : XmdState g msg dst (c.cpu s) where
  pc := h.pc
  stack := h.stack
  held := h.held
  link := h.link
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
  literalAligned := h.literalAligned

theorem prepare_hash (h : HeaderFacts l msg dst t s)
    (stack : s.reg 2 = top) (target : c.base = base + BitVec.ofInt 64 CallSite.xmd.delta)
    (img : HashImage g (entered .xmd base s)) :
    PreparedHash base g msg dst (entered .xmd base s) := by
  have r := entered_effect .xmd base s
  refine ⟨in_view ?_,img.code,r.work.trans h.work,r.point.trans h.point,r.link⟩
  refine {
    pc := r.pc.trans target.symm
    stack := r.stack.trans stack
    held := img.held
    link := img.link
    access := img.access
    msgReg := r.first.trans h.msg
    dstReg := r.second.trans h.dst
    length := r.third.trans h.length
    work := by simpa (config := {decide := true}) [entered,CallSite.arguments,Crypto.BlsFp2Sgn0.RISCV64.execute,Crypto.RISCV64.CPU.reg,Crypto.RISCV64.CPU.put] using h.scratch
    out := by simpa (config := {decide := true}) [entered,CallSite.arguments,Crypto.BlsFp2Sgn0.RISCV64.execute,Crypto.RISCV64.CPU.reg,Crypto.RISCV64.CPU.put] using h.output
    packet := by rw [r.memory];exact h.packet
    literalValid := img.literalValid
    literalHeld := img.literalHeld
    literal := img.literal
    literalAligned := img.literalAligned
  }

#print axioms encode_view
#print axioms in_view
#print axioms prepare_hash

end Crypto.BlsHashToG2Point.RISCV64.Stages
