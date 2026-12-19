import Proofs.BlsSign.RISCVEntry
import Proofs.BlsSign.RISCVSecret
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsXmd.ARM64 (Same)

def launch (base : Address) (a : CPU) := entered .secret base (start a)

structure Launched (l : Layout) (msg : Input l.child l.msg) (base : Address) (a s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 CallSite.secret.delta
  link : s.reg 1#5 = base + 44#64
  ptr : s.reg 10#5 = l.key
  scalar : s.reg 11#5 = a.reg 2 - 144#64
  stack : s.reg 2 = a.reg 2 - 144#64
  frame : Frame (a.reg 2) 3232 a.mem s.mem
  saved : Same (spills a) s.mem (stackRegion (a.reg 2) 112)
  message : s.reg 18 = msg.region.base
  work : s.reg 19 = l.scratch.base
  signature : s.reg 20 = l.output
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4


theorem Entry.at_parser (p : Entry l msg dst base a) :
    Launched l msg base a (launch base a) := by
  have h : Captured a (start a) := capture_effect a
  have room := p.inputs.room
  have f := saved_frame room h
  have e := entered_effect .secret base (start a)
  obtain ⟨m,w⟩ := parser_args base (start a)
  unfold launch
  refine ⟨e.pc,e.link,e.first.trans (h.savedKey.trans p.inputs.secret),e.second.trans h.stack,
    ?_,?_,?_,m.trans (h.savedMsg.trans p.inputs.message),w.trans (h.work.trans p.inputs.work),
    e.point.trans (h.signature.trans p.inputs.point),e.gp.trans h.gp,e.tp.trans h.tp⟩
  · exact e.stack.trans h.stack
  · rw [e.memory];exact f
  · rw [e.memory,h.memory];exact fun _ _ => rfl

theorem Launched.key (p : Launched l msg base a s) (v : Space l (a.reg 2) 3232) :
    BlsSkToPk.RISCV64.key s = inputKey l a := by
  rw [BlsSkToPk.RISCV64.key,p.ptr,inputKey,p.frame.key_kept v]

#print axioms Entry.at_parser
#print axioms Launched.key

end Crypto.BlsSign.RISCV64.Stages
