import Proofs.BlsHashToG2Point.RISCVCode
import Proofs.BlsHashToG2Point.Packet
import Proofs.BlsHashToG2Point.RISCVXmdPlan
import Proofs.BlsXmd.RISCVEnter

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.Baseline (Address)
open Crypto.BlsXmd.RISCV64 (Context Enter lengthRegion domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {c : Context} {top : Address} {s : Crypto.RISCV64.CPU}
  {msg : Input l l.msg} {dst : Input l l.dst}

structure XmdState (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (s : Crypto.RISCV64.CPU) : Prop where
  pc : s.pc = c.base
  stack : s.reg 2#5 = top
  held : ∀ q, g.plan.save.Contains q → c.sc.exclusive q
  link : (s.reg 1#5).toNat % 2 = 0
  access : BlsXmd.ARM64.Access c.sc s.mem
  msgReg : s.reg 10#5 = msg.region.base
  dstReg : s.reg 11#5 = dst.region.base
  length : s.reg 12#5 = l.work.base
  work : s.reg 13#5 = l.addr .xmd
  out : s.reg 14#5 = l.addr .buffer
  packet : Packet l msg dst s.mem
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ p, (domainRegion c).Contains p → c.sc.shared p
  literal : Holds s.mem (domainRegion c).base oversizeDstPrefix
  literalAligned : (domainRegion c).base.toNat % 8 = 0

theorem Grant.enter (g : Grant l c top)
    (a : msg.Grant c.sc top 592) (b : dst.Grant c.sc top 592)
    (e : XmdState g msg dst s) :
    Enter g.plan (g.input msg a) (g.input dst b) s := by
  have len : lengthRegion s = l.area .length := by
    rw [lengthRegion,e.length,l.length_area]
  have away : (domainRegion c).Disjoint g.plan.work :=
    fun p hit => g.separate p (e.literalHeld p hit.1) (g.work _ hit.2)
  exact {
    pc := e.pc
    stack := by rw [e.stack]; rfl
    align := by rw [e.length]; exact g.valid.scratchAligned
    link := e.link
    held := e.held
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
    literal := ⟨e.literalAligned,e.literalValid,e.literalHeld,away,e.literal⟩
    literalAway := fun p hit => g.separate p (e.literalHeld p hit.1) (g.buffer _ hit.2)
    literalSave := fun p hit => g.separate p (e.literalHeld p hit.1) (e.held _ hit.2) }

#print axioms Grant.enter

end Crypto.BlsHashToG2Point.RISCV64
