import Proofs.BlsHashToG2Point.X86Front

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
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.X86_64.SHA (stablePlatform)

variable {l : Layout} {top : BitVec 64} {c : Context}

structure HashStart (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a s : Cpu) : Prop where
  prepared : PreparedHash base g msg dst s
  frame : Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0
  saved : Footprint l top 2752 (l.initialized (byteView (Crypto.ChaCha20.X86_64.execute X86_64.capture a).mem)) (byteView s.mem) .field0
  platform : stablePlatform s = stablePlatform a

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}


structure Calling (base : BitVec 64) (auth : Authority) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a s : Cpu) : Prop where
  pc : s.rip = base + 63#64
  stack : s.regs.get .rsp = top
  frame : Footprint l (a.regs.get .rsp) 2808 (byteView a.mem) (byteView s.mem) .field0
  ready : ReadyToBranch hasADX base auth s
  facts : HeaderFacts l msg dst (Crypto.ChaCha20.X86_64.execute X86_64.capture a) s
  platform : platformState s = platformState a

theorem Initial.calling (p : Initial base auth g msg dst a) :
    Calling base auth g msg dst a (headerState (Crypto.ChaCha20.X86_64.execute X86_64.capture a)) := by
  have facts := saved_inputs p.inputs p.capture
  have frame := through_header p.inputs p.capture facts
  have pc := p.here p.capture
  have start := p.atTop p.capture

  have x := p.ready (.start _) p.live
  have saved := Wrapper.capture_linked p.pc p.live x.loaded x.code
    (Wrapper.capture_grants _ _ p.live p.save)
  refine ⟨?_,facts.stack.trans start,frame,p.ready frame (facts.live.trans p.capture.live),facts,?_⟩
  · rw [facts.pc,pc,BitVec.add_assoc];rfl

  · have y := p.ready (saved_frame p.inputs.room p.capture) p.capture.live
    have written := Wrapper.header_linked pc p.capture.live y.loaded y.code (p.header p.capture)
    exact written.keeps_platform.trans saved.keeps_platform

theorem Calling.invoke (h : Calling base auth g msg dst a s) (p : Initial base auth g msg dst a) :
    CanInvoke hasADX .xmd auth s := by
  have g := p.supply s h.frame
  have push : LinkAccess auth s := by
    rintro q ⟨j,hj,rfl⟩
    change canonical (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧
      auth.writable (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    rw [h.stack]
    have small := g.room.narrow (by decide : 8 ≤ 2752)
    exact g.stackWrite _ (g.room.sub (by decide : 8 ≤ 2752)
      (Crypto.ARM64.Imported.caller_region_contains_offset _ small.stack j hj))
  exact push.invoke _ h.pc h.ready.live h.ready.code

theorem Initial.start (p : Initial base auth g msg dst a) (h : Calling base auth g msg dst a s)
    (path : LinkedReplay (profileWrapperFamily hasADX base) auth s e (entered hasADX .xmd s)) :
    HashStart base g msg dst a (entered hasADX .xmd s) := by

  have granted := p.supply s h.frame
  have target := granted.target .xmd
  have r := entered_effect (base := base) .xmd h.pc h.ready.live target
  have stack : (entered hasADX .xmd s).regs.get .rsp = top - 8#64 := by rw [r.stack,h.stack]
  have frame : Footprint l top 2752 (byteView s.mem) (byteView (entered hasADX .xmd s).mem) .field0 :=
    (Footprint.start _).push (byte_retained _ _) (r.outside granted.room h.stack)
  have full := h.frame.join p.inputs.room p.topEq frame
  have image := p.hash _ full (r.pc.trans p.hashBase.symm) stack r.link
  have direction : s.flags.df = false := by
    have df : s.flags.df = a.flags.df := congrArg (fun v => v.2.2.2.2.2) h.platform
    exact df.trans p.dir
  have fixed := path.keeps_platform.trans h.platform
  refine ⟨prepare_hash h.facts h.pc h.stack p.hashBase h.ready.live target direction granted.room
    p.msgGrant p.dstGrant image,full,?_,?_⟩
  · rw [← h.facts.memory]
    exact frame
  · exact congrArg (fun v => (v.1,v.2.1,v.2.2.2)) fixed

#print axioms Initial.calling
#print axioms Calling.invoke
#print axioms Initial.start

end Crypto.BlsHashToG2Point.X86_64.Stages
