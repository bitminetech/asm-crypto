import Proofs.BlsHashToG2.RISCVPoint
import Proofs.BlsHashToG2.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.RISCV64 (Context)

structure Resumed (l : Layout) (base : Address) (a s : CPU) : Prop where
  exit : Exit a s
  effect : Hashed l (a.reg 2) 3392 a.mem s.mem
  answer : BlsHashToG2Point.Answer l.child s.mem (s.reg 10#5)
  pc : s.pc = base + 76#64
  slot : s.reg 21#5 = l.work.base
  output : s.reg 20#5 = l.output

theorem Resumed.view (h : Resumed l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

private theorem kept (u : CPU) :
    (afterGate u).reg 3#5 = u.reg 3 ∧ (afterGate u).reg 4#5 = u.reg 4 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.after_call {u : CPU} (cap : Captured a u)
    (e : Entered .point base (afterGate u) t) (p : Entry l msg dst base a) (fits : l.fits)
    (h : BlsHashToG2Point.RISCV64.Stages.Outcome l.child t s) :
    Resumed l base a s := by
  have w : Worker l msg dst a t := p.inputs.worker cap fits e
  have room := p.inputs.room
  have child := Hashed.from_worker room.valid fits h.frame
  rw [w.stack] at child
  have bound : 304 + 3088 ≤ 3392 := by decide
  have full := Hashed.compose room bound w.frame child
  have preserve := Hashed.keep room bound child

  have save : t.mem = spills a := e.memory.trans cap.memory
  have fix := kept u
  refine ⟨?_,full,h.answer,h.returned.trans e.link,(h.abi.saved 6).trans w.slot,(h.abi.saved 5).trans w.output⟩
  refine ⟨room.smaller (by decide : 112 ≤ 3392),h.abi.stack.trans w.stack,?_,
    h.abi.gp.trans (e.gp.trans (fix.1.trans cap.gp)),h.abi.tp.trans (e.tp.trans (fix.2.trans cap.tp))⟩
  rw [← save]
  exact preserve.sub (fun _ hit => (room.narrow (by decide : 304 ≤ 3392)).sub (by decide) hit)

theorem Entry.resumed (p : Entry l msg dst base a) (fits : l.fits)
    (h : BlsHashToG2Point.RISCV64.Stages.Outcome l.child (request base a) s) :
    Resumed l base a s :=
  p.after_call (Stages.saved a) (entered_effect .point base (gateEnd a)) fits h

#print axioms Resumed.view
#print axioms Entry.after_call
#print axioms Entry.resumed

end Crypto.BlsHashToG2.RISCV64.Stages
