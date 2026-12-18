import Proofs.BlsHashToG2Point.RISCVFront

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
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

variable {l : Layout} {top : BitVec 64} {c : Context}

structure HashStart (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a s : CPU) : Prop where
  prepared : PreparedHash base g msg dst s
  frame : Footprint l (a.reg 2) 3088 a.mem s.mem .field0
  saved : Footprint l top 2976 (l.initialized (Crypto.BlsFp2Sgn0.RISCV64.execute RISCV64.capture a).mem) s.mem .field0
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : CPU} {e f : List (List Access)}


structure Calling (base : BitVec 64) (sc : BorrowScope) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a s : CPU) : Prop where
  pc : s.pc = base + 74#64
  stack : s.reg 2 = top
  frame : Footprint l (a.reg 2) 3088 a.mem s.mem .field0
  ready : ReadyToBranch base s
  facts : HeaderFacts l msg dst (Crypto.BlsFp2Sgn0.RISCV64.execute RISCV64.capture a) s

theorem Initial.calling (p : Initial base sc g msg dst a) :
    Calling base sc g msg dst a (headerState (Crypto.BlsFp2Sgn0.RISCV64.execute RISCV64.capture a)) := by
  have facts := saved_inputs p.inputs p.capture
  have frame := through_header p.inputs p.capture facts
  have pc := p.here p.capture
  have start := p.atTop p.capture
  refine ⟨?_,facts.stack.trans start,frame,p.ready frame,facts⟩
  · rw [facts.pc,pc,BitVec.add_assoc];rfl

private theorem header_fixed (s : CPU) :
    ((headerState s).reg 3 = s.reg 3) ∧ ((headerState s).reg 4 = s.reg 4) := by
  simp (config := {decide := true}) [headerState,CPU.reg,CPU.write,CPU.put]

theorem Initial.start (p : Initial base sc g msg dst a) (h : Calling base sc g msg dst a s)
    (he : s = headerState (Crypto.BlsFp2Sgn0.RISCV64.execute RISCV64.capture a)) :
    HashStart base g msg dst a (entered .xmd base s) := by
  have r := entered_effect .xmd base s
  have full : Footprint l (a.reg 2) 3088 a.mem (entered .xmd base s).mem .field0 := by
    rw [r.memory];exact h.frame
  have image := p.hash _ full (r.pc.trans p.hashBase.symm) (r.stack.trans h.stack) r.link
  refine ⟨prepare_hash h.facts h.stack p.hashBase image,full,?_,?_ ,?_ ⟩
  · rw [r.memory,h.facts.memory];exact .start _

  all_goals obtain ⟨f0,f1⟩ := header_fixed (Crypto.BlsFp2Sgn0.RISCV64.execute RISCV64.capture a)
  · apply r.gp.trans
    rw [he]
    exact f0.trans p.capture.gp
  · apply r.tp.trans
    rw [he]
    exact f1.trans p.capture.tp

#print axioms Initial.calling
#print axioms Initial.start

end Crypto.BlsHashToG2Point.RISCV64.Stages
