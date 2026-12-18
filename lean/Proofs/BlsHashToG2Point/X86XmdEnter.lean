import Proofs.BlsHashToG2Point.X86Code
import Proofs.BlsHashToG2Point.Packet
import Proofs.BlsHashToG2Point.X86XmdPlan
import Proofs.BlsXmd.X86Enter

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.X86_64

open Crypto.Baseline (Address)
open Crypto.BlsXmd.X86_64 (Context Enter lengthRegion domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (callerStack)

variable {l : Layout} {c : Context} {top : Address} {s : X86.Cpu}
  {msg : Input l l.msg} {dst : Input l l.dst}

structure XmdState (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (s : X86.Cpu) : Prop where
  pc : s.rip = c.base
  stack : s.regs.get .rsp = top - 8#64
  live : s.ms = none
  direction : s.flags.df = false
  saved : BlsXmd.X86_64.Stack c s
  msgReg : s.regs.get .rdi = msg.region.base
  dstReg : s.regs.get .rsi = dst.region.base
  length : s.regs.get .rdx = l.work.base
  work : s.regs.get .rcx = l.addr .xmd
  out : s.regs.get .r8 = l.addr .buffer
  packet : Packet l msg dst (byteView s.mem)
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ p, (domainRegion c).Contains p → c.sc.shared p
  literal : Holds (byteView s.mem) (domainRegion c).base oversizeDstPrefix
  literalSave : (domainRegion c).Disjoint g.plan.save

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
    stack := by
      rw [callerStack,e.stack]
      change top - 8#64 - 48#64 - 24#64 = top - 80#64
      bv_omega
    saved := e.saved
    live := e.live
    direction := e.direction
    align := by rw [e.length]; exact g.valid.scratchAligned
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
    length := by rw [byteView_read64,e.length]; exact e.packet.length
    size := e.packet.capacity
    literal := ⟨e.literalValid,e.literalHeld,away,e.literal⟩
    literalAway := fun p hit => g.separate p (e.literalHeld p hit.1) (g.buffer _ hit.2)
    literalSave := e.literalSave }

#print axioms Grant.enter

end Crypto.BlsHashToG2Point.X86_64
