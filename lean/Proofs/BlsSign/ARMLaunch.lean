import Proofs.BlsSign.ARMEntry
import Proofs.BlsSign.ARMSecret
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsXmd.ARM64 (Same)

def launch (a : State) := entered .secret (start a)

structure Launched (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 CallSite.secret.delta
  link : s.readReg64 .lr = base + 60#64
  ptr : s.readReg64 .x0 = l.key
  scalar : s.readReg64 .x1 = a.sp - 128#64
  stack : s.sp = a.sp - 128#64
  frame : Frame (a.sp) 3136 a.mem s.mem
  saved : Same (frameMem a 96#64) s.mem (stackRegion (a.sp) 96)
  message : s.readReg64 .x20 = msg.region.base
  work : s.readReg64 .x21 = l.scratch.base
  signature : s.readReg64 .x22 = l.output
  live : s.status = .Running
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0


theorem Entry.at_parser (p : Entry l msg dst base a) :
    Launched l msg base a (launch a) := by
  have h : CaptureFacts a (start a) := p.capture
  have room := p.inputs.room
  have f := saved_frame room h
  have here : (start a).pc = base + 48#64 := by rw [h.pc,p.pc]
  have e := entered_effect .secret base (start a) here
  obtain ⟨m,w⟩ := parser_args (start a)
  obtain ⟨reg,vec,fp,tp⟩ := entered_fixed .secret (start a)
  unfold launch
  refine ⟨e.pc,e.link,e.first.trans (h.savedKey.trans p.inputs.secret),e.second.trans h.stack,
    ?_,?_,?_,m.trans (h.savedMsg.trans p.inputs.message),w.trans (h.work.trans p.inputs.work),
    e.point.trans (h.signature.trans p.inputs.point),e.live.trans (h.live.trans p.live),reg.trans h.platform,
    vec.trans h.vectors,fp.trans h.fpsr,tp.trans h.threadPointer⟩
  · exact e.stack.trans h.stack
  · rw [e.memory];exact f
  · rw [e.memory,h.memory];exact fun _ _ => rfl

theorem Launched.key (p : Launched l msg base a s) (v : Space l (a.sp) 3136) :
    BlsSkToPk.ARM64.key s = inputKey l a := by
  rw [BlsSkToPk.ARM64.key,p.ptr,inputKey,p.frame.key_kept v]

#print axioms Entry.at_parser
#print axioms Launched.key

end Crypto.BlsSign.ARM64.Stages
