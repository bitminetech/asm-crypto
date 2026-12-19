import Proofs.BlsSign.X86Entry
import Proofs.BlsSign.X86Secret
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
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
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

def launch (fast : Bool) (a : Cpu) := entered fast .secret (start a)

structure Launched (l : Layout) (msg : Input l.child l.msg) (fast : Bool) (base : Address) (a s : Cpu) : Prop where
  pc : s.rip = CallSite.secret.target fast base
  link : s.mem.readSize .q (s.regs.get .rsp) = base + 38#64
  ptr : s.regs.get .rdi = l.key
  scalar : s.regs.get .rsi = a.regs.get .rsp - 88#64
  stack : s.regs.get .rsp = a.regs.get .rsp - 96#64
  frame : Frame (a.regs.get .rsp) 2904 (byteView a.mem) (byteView s.mem)
  saved : Same (byteView (pushedMemory a 6)) (byteView s.mem) (stackRegion (a.regs.get .rsp) 48)
  message : s.regs.get .rbp = msg.region.base
  work : s.regs.get .r12 = l.scratch.base
  signature : s.regs.get .r13 = l.output
  live : s.ms = none


theorem Entry.at_parser (p : Entry l msg dst base fast auth a) (target : canonical (CallSite.secret.target fast base) = true) :
    Launched l msg fast base a (launch fast a) := by
  have h : Captured a (start a) := p.capture
  have room := p.inputs.room
  have f := saved_frame room h
  have here : (start a).rip = base + 26#64 := by rw [h.pc,p.pc]
  have e := entered_effect .secret (base := base) here h.live target
  obtain ⟨m,w⟩ := parser_args here h.live target
  unfold launch
  refine ⟨e.pc,e.link,e.first.trans (h.savedKey.trans p.inputs.secret),e.second.trans h.stack,
    ?_,?_,?_,m.trans (h.savedMsg.trans p.inputs.message),w.trans (h.work.trans p.inputs.work),
    e.point.trans (h.signature.trans p.inputs.point),e.live⟩
  · rw [e.stack,h.stack,BitVec.sub_sub]
    rfl
  · exact ⟨byte_retained _ _,fun q away => (push_frame e room h.stack q away).trans (f.outside q away)⟩
  · have keep := push_keep e room h.stack
    rw [h.memory] at keep
    exact keep.sub (fun q hit => Space.sub (child := 48)
      (show Space l (a.regs.get .rsp) 88 from
        ⟨room.valid,Nat.le_trans (by decide) room.available,
        fun p z => room.key p ⟨room.sub (by decide) z.1,z.2⟩,
        fun p z => room.scratch p ⟨room.sub (by decide) z.1,z.2⟩,
        fun p z => room.output p ⟨room.sub (by decide) z.1,z.2⟩⟩) (by decide) hit)

theorem Launched.key (p : Launched l msg fast base a s) (v : Space l (a.regs.get .rsp) 2904) :
    BlsSkToPk.X86_64.key s = inputKey l a := by
  rw [BlsSkToPk.X86_64.key,p.ptr,inputKey,p.frame.key_kept v]

#print axioms Entry.at_parser
#print axioms Launched.key

end Crypto.BlsSign.X86_64.Stages
