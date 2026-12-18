import Proofs.BlsHashToG2Point.ARMCode
import Proofs.BlsHashToG2Point.Packet
import Proofs.BlsHashToG2Point.ARMXmdPlan
import Proofs.BlsXmd.ARMEnter

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.ARM64

open Crypto.Baseline (Address)
open Crypto.BlsXmd.ARM64 (Context Enter lengthRegion domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {c : Context} {top : Address} {s : Arm64.State}
  {msg : Input l l.msg} {dst : Input l l.dst}

structure XmdState (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (s : Arm64.State) : Prop where
  pc : s.pc = c.base
  stack : s.sp = top
  live : s.status = .Running
  align : s.spAligned = true
  access : BlsXmd.ARM64.Access c.sc s.mem
  msgReg : s.readReg64 .x0 = msg.region.base
  dstReg : s.readReg64 .x1 = dst.region.base
  length : s.readReg64 .x2 = l.work.base
  work : s.readReg64 .x3 = l.addr .xmd
  out : s.readReg64 .x4 = l.addr .buffer
  packet : Packet l msg dst s.mem
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ p, (domainRegion c).Contains p → c.sc.shared p
  literal : Holds s.mem (domainRegion c).base oversizeDstPrefix

theorem Grant.enter (g : Grant l c top)
    (a : msg.Grant c.sc top 512) (b : dst.Grant c.sc top 512)
    (e : XmdState g msg dst s) :
    Enter g.plan (g.input msg a) (g.input dst b) s := by
  have len : lengthRegion s = l.area .length := by
    rw [lengthRegion,e.length,l.length_area]
  have away : (domainRegion c).Disjoint g.plan.work :=
    fun p hit => g.separate p (e.literalHeld p hit.1) (g.work _ hit.2)
  exact {
    pc := e.pc
    live := e.live
    stack := by rw [e.stack]; rfl
    align := e.align
    held := g.held
    access := e.access
    msgReg := e.msgReg
    dstReg := e.dstReg
    workReg := e.work
    outReg := e.out
    message := e.packet.message
    tag := e.packet.domain
    lengthValid := len.symm ▸ g.valid.area .length
    lengthHeld := by rw [len]; exact g.length
    lengthAway := by
      rw [len]
      exact fun p hit => g.toXmdSpace.save_area .length p ⟨hit.2,hit.1⟩
    length := by rw [e.length]; exact e.packet.length
    size := e.packet.capacity
    literal := ⟨e.literalValid,e.literalHeld,away,e.literal⟩
    literalAway := fun p hit => g.separate p (e.literalHeld p hit.1) (g.buffer _ hit.2)
    literalSave := fun p hit => g.separate p (e.literalHeld p hit.1) (g.held _ hit.2) }

#print axioms Grant.enter

end Crypto.BlsHashToG2Point.ARM64
