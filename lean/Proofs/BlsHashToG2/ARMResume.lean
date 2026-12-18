import Proofs.BlsHashToG2.ARMPoint
import Proofs.BlsHashToG2.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.ARM64 (Context)

structure Resumed (l : Layout) (base : Address) (fast : Bool) (a s : Arm64.State) : Prop where
  exit : Exit fast a s
  effect : Hashed l a.sp 3296 a.mem s.mem
  answer : BlsHashToG2Point.Answer l.child s.mem (s.readReg64 .x0)
  pc : s.pc = base + 100#64
  slot : s.readReg64 .x23 = l.work.base
  output : s.readReg64 .x22 = l.output

theorem Resumed.view (h : Resumed l base fast a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsXmd.ARM64 (vector_registers)
variable {c : Context}

private theorem kept (u : State) :
    (afterGate u).readReg64 .x18 = u.readReg64 .x18 ∧
    (afterGate u).vregs = u.vregs ∧ (afterGate u).fpsr = u.fpsr ∧
    (afterGate u).tpidrEl0 = u.tpidrEl0 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Entry.resumed (p : Entry l msg dst base a) (fits : l.fits)
    (h : BlsHashToG2Point.ARM64.Stages.Outcome l.child c (request a) s) :
    Resumed l base c.image.fast a s := by
  have e := p.to_worker fits
  have w : Worker l msg dst a (request a) := p.inputs.worker p.capture fits e
  have room := p.inputs.room
  have child := Hashed.from_worker room.valid fits h.frame
  rw [w.stack] at child
  have bound : 288 + 3008 ≤ 3296 := by decide
  have full := Hashed.compose room bound w.frame child
  have preserve := Hashed.keep room bound child

  have cap := p.capture
  obtain ⟨x,v,f,tp⟩ := entered_fixed .point (gateEnd a)
  obtain ⟨x₀,v₀,f₀,tp₀⟩ := kept (start a)
  have vec : (request a).vregs = a.vregs := v.trans (v₀.trans cap.vectors)
  have save : (request a).mem = frameMem a 96#64 := e.memory.trans cap.memory
  refine ⟨?_,full,h.answer,h.returned.trans e.link,(congrFun h.abi.nonvolatile 5).trans w.slot,
    (congrFun h.abi.nonvolatile 4).trans w.output⟩
  refine ⟨room.smaller (by decide : 96 ≤ 3296),h.abi.stack.trans w.stack,?_,p.aligned,h.live,
    fun i => full.access.reads _ _ (p.read i),?_,h.abi.vectors.trans (vector_registers vec),
    fun z => (h.abi.scalar z).trans vec,h.abi.fpsr.trans (f.trans (f₀.trans cap.fpsr)),
    h.abi.threadPointer.trans (tp.trans (tp₀.trans cap.threadPointer))⟩
  · rw [← save]
    exact preserve.sub (fun _ hit => (room.narrow (by decide : 288 ≤ 3296)).sub (by decide) hit)
  · exact (congrFun h.abi.nonvolatile 0).trans (x.trans (x₀.trans cap.platform))

#print axioms Resumed.view
#print axioms Entry.resumed

end Crypto.BlsHashToG2.ARM64.Stages
