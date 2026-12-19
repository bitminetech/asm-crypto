import Proofs.BlsHashToG2.ARMAffinePair
import Proofs.BlsHashToG2.ARMEncRun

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


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsFpToBytes.ARM64.StandardCall.HashCaller (Ready Run Install clip)

variable {i : Fin 4}

def encoder (i : Fin 4) : CallSite := (#v[.x0,.x1,.y0,.y1] : Vector CallSite 4)[i.val]
def encodedBase (base : Address) := base + BitVec.ofInt 64 CallSite.x0.delta
def encReturn (i : Fin 4) : Nat := (encoder i).offset + 4

structure EncSupply (l : Layout) (base : Address) (a : Arm64.State) : Prop where
  aligned : a.sp.toNat % 16 = 0
  link : ∀ i, (base + BitVec.ofNat 64 (encReturn i)).toNat % 4 = 0
  install : ∀ (i : Fin 4) s, View l a s → s.pc = encodedBase base →
    s.readReg64 .x0 = (chunk (savedAt a.sp 288) i).base → s.readReg64 .x1 = (chunk l.output i).base →
    s.sp = savedAt a.sp 288 →
    Install (encodedBase base) (clip (encodedBase base) s)

theorem enc_pc (e : Entered (encoder i) base s t) : t.pc = encodedBase base := by
  rw [e.pc]
  fin_cases i <;> rfl


theorem enc_arguments (i : Fin 4) (s : Arm64.State) :
    (encoder i).first s = (chunk s.sp i).base ∧
    (encoder i).second s = (chunk (s.readReg64 .x22) i).base := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem Writing.ready (w : Writing l base fast a i.val (encoder i).start s)
    (p : Entry l msg dst base a) (g : EncSupply l base a)
    (e : Entered (encoder i) base s t) :
    Ready l a.sp (encodedBase base) i t := by
  have room := p.inputs.room
  have data : Packing l a.sp 3296 288 i.val a.mem t.mem := by
    rw [e.memory];exact w.packed
  have src := e.first.trans (enc_arguments i s).1
  have dst := e.second.trans (enc_arguments i s).2

  rw [w.exit.stack] at src
  rw [w.output] at dst
  have stack : t.sp = savedAt a.sp 288 :=
    e.stack.trans w.exit.stack
  have v : View l a t := packing_view data
  have bound := room.available
  have align := g.aligned
  have pos := Crypto.HMACSHA256.frame_base_end a.sp 288 (by omega)
  have source : (savedAt a.sp 288).toNat % 8 = 0 := by
    unfold savedAt
    omega
  refine ⟨⟨room,w.packed.fits,by decide,by decide⟩,enc_pc e,src,dst,stack,data.valid i,source,?_,?_,e.live.trans w.exit.live,
    g.install i t v (enc_pc e) src dst stack⟩

  · rw [State.spAligned,stack,savedAt,
      BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq p.aligned) (by decide)]
    decide
  · rw [e.link];exact g.link i

#print axioms enc_pc
#print axioms enc_arguments
#print axioms Writing.ready

end Crypto.BlsHashToG2.ARM64.Stages
