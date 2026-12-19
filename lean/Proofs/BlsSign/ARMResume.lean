import Proofs.BlsSign.ARMPoint
import Proofs.BlsSign.Decision

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.BlsSkToPk (accepted)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsXmd.ARM64 (Same)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsXmd.ARM64 (Context)

structure Resumed (l : Layout) (base : Address) (fast : Bool) (a s : Arm64.State) : Prop where
  exit : Exit fast a s
  effect : Hashed l a.sp 3136 a.mem s.mem
  answer : BlsHashToG2Point.Answer l.child s.mem (s.readReg64 .x0)
  pc : s.pc = base + 112#64
  scalar : ∀ k, BlsSecretKey.reference (inputKey l a) = some k →
    (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (a.sp - 128#64)).value =
      EthLib.Base.ByteOrder.ofLE k
  slot : s.readReg64 .x23 = l.work.base
  output : s.readReg64 .x22 = l.output

theorem Resumed.view (h : Resumed l base fast a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsXmd.ARM64 (vector_registers)
variable {c : Context}


theorem Entry.resumed {u : State} (p : Entry l msg dst base a) (fits : l.fits)
    (d : Decided l msg base a u) (ok : accepted (inputKey l a) = true)
    (h : BlsHashToG2Point.ARM64.Stages.Outcome l.child c (request u) s) :
    Resumed l base c.image.fast a s := by
  have e := d.to_worker p ok fits
  obtain ⟨w,first⟩ := d.worker p ok fits e
  have w : Worker l msg dst a (request u) := w
  have room := p.inputs.room
  have child := Hashed.from_worker room.valid fits h.frame
  rw [w.stack] at child
  have bound : 128 + 3008 ≤ 3136 := by decide
  have full := Hashed.compose room bound w.frame child
  have preserve := Hashed.keep room bound child
  have same := first.trans (preserve.sub (fun _ hit =>
    (room.narrow (by decide : 128 ≤ 3136)).sub (by decide : 128 ≤ 128) hit))
  have saves := d.frame.data.preserved.trans (same.sub (fun _ hit =>
    (room.narrow (by decide : 128 ≤ 3136)).sub (by decide : 96 ≤ 128) hit))
  have scalar := d.frame.data.retain room (by decide) (by decide) same
  have cap := d.frame.gate
  obtain ⟨x,v,f,tp⟩ := entered_fixed .point (afterGate u)
  have vec : (request u).vregs = a.vregs := v.trans cap.vectors
  refine ⟨?_,full,h.answer,h.returned.trans e.link,scalar,(congrFun h.abi.nonvolatile 5).trans w.slot,
    (congrFun h.abi.nonvolatile 4).trans w.output⟩
  exact ⟨room.smaller (by decide),h.abi.stack.trans w.stack,saves,p.aligned,h.live,
    fun i => full.access.reads _ _ (p.read i),(congrFun h.abi.nonvolatile 0).trans (x.trans cap.platform),
    h.abi.vectors.trans (vector_registers vec),fun z => (h.abi.scalar z).trans vec,
    h.abi.fpsr.trans (f.trans cap.fpsr),h.abi.threadPointer.trans (tp.trans cap.threadPointer)⟩

#print axioms Resumed.view
#print axioms Entry.resumed

end Crypto.BlsSign.ARM64.Stages
