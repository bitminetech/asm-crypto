import Proofs.BlsHashToG2Point.X86Packet
import Proofs.BlsHashToG2Point.X86XmdResume
import Proofs.BlsHashToG2Point.X86HeaderReplay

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

variable {l : Layout} {top : BitVec 64} {c : Context}

structure HashImage (g : Grant l c top) (s : Cpu) : Prop where
  code : BlsXmd.X86_64.Loaded c s
  saved : BlsXmd.X86_64.Stack c s
  literalValid : (domainRegion c).Valid
  literalHeld : ∀ p, (domainRegion c).Contains p → c.sc.shared p
  literal : Holds (byteView s.mem) (domainRegion c).base oversizeDstPrefix
  literalSave : (domainRegion c).Disjoint g.plan.save

structure PreparedHash (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (s : Cpu) : Prop where
  setup : XmdState g msg dst s
  code : BlsXmd.X86_64.Loaded c s
  work : s.regs.get .rbx = l.work.base
  point : s.regs.get .rbp = l.point
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 68#64

variable {base : BitVec 64} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {s t : Cpu} {fast : Bool}


theorem prepare_hash (h : HeaderFacts l msg dst t s) (ps : s.rip = base + 63#64)
    (stack : s.regs.get .rsp = top) (target : c.base = CallSite.xmd.target fast base)
    (live : s.ms = none)
    (allowed : canonical (CallSite.xmd.target fast base) = true)
    (dir : s.flags.df = false) (room : Room l top 2752)
    (a : msg.Grant c.sc top 592) (b : dst.Grant c.sc top 592)
    (img : HashImage g (entered fast .xmd s)) :
    PreparedHash base g msg dst (entered fast .xmd s) := by

  have r := entered_effect (site := .xmd) ps live allowed
  have call := call_effect (base := base) fast .xmd s ps live allowed
  have push (p : Val) (away : ¬(stackRegion top 592).Contains p) :
      (byteView (entered fast .xmd s).mem).cells p = (byteView s.mem).cells p := by
    rw [r.memory,Crypto.X86_64.byteView_write64,stack]
    apply Crypto.ARM64.Imported.write64_cells_outside
    exact Crypto.ARM64.Imported.caller_outside_delta _ (room.narrow (by decide : 8 ≤ 2752)).stack p
      (fun hit => away ((room.narrow (by decide : 592 ≤ 2752)).sub (by decide : 8 ≤ 592) hit))
  have packet := Packet.keep (n := byteView (entered fast .xmd s).mem) h.packet
    (fun p hit => push p (fun y => a.stack p ⟨hit,y⟩))
    (fun p hit => push p (fun y => b.stack p ⟨hit,y⟩)) room.valid
    (fun p hit => r.outside room stack p (fun y => room.work p ⟨y,hit⟩))
  have effect : entered fast .xmd s = _ := call
  refine ⟨?_ ,img.code,r.work.trans h.work,r.point.trans h.point,r.link⟩
  refine {
    pc := r.pc.trans target.symm
    stack := by rw [r.stack,stack]
    live := r.live
    direction := by rw [effect];exact dir
    saved := img.saved
    msgReg := r.first.trans h.msg
    dstReg := r.second.trans h.dst
    length := r.third.trans h.length
    work := by rw [effect];simpa (config := {decide := true}) [Regs.get_set_ne] using h.scratch
    out := by rw [effect];simpa (config := {decide := true}) [Regs.get_set_ne] using h.output
    packet := packet
    literalValid := img.literalValid
    literalHeld := img.literalHeld
    literal := img.literal
    literalSave := img.literalSave
  }

#print axioms prepare_hash

end Crypto.BlsHashToG2Point.X86_64.Stages
