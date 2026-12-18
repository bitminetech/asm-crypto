import Proofs.BlsHashToG2.ARMInfinity
import Proofs.BlsHashToG2.ARMAffineRun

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
open EthLib.Cryptography.Bls (G2)
variable {q : G2}

open Crypto.BlsG2Affine.ARM64.HashCaller (Ready Install)

def affineBase (base : Address) := base + BitVec.ofInt 64 CallSite.affine.delta

structure AffineSupply (l : Layout) (base : Address) (a : Arm64.State) : Prop where
  aligned : a.sp.toNat % 16 = 0
  link : (base+204#64).toNat % 4 = 0
  install : ∀ s, View l a s → s.pc = affineBase base →
    s.readReg64 .x0 = l.temp → s.readReg64 .x1 = savedAt a.sp 288 →
    s.sp = savedAt a.sp 288 → Install (affineBase base) s

theorem Cursor.to_affine (h : Cursor l base fast a q 192 s) :
    Entered .affine base s (entered .affine s) :=
  entered_effect .affine base s h.pc

theorem Cursor.affine_data (h : Cursor l base fast a q 192 s)
    (e : Entered .affine base s t) :
    Hashed l a.sp 3296 a.mem t.mem ∧ Computed l t.mem q := by
  rw [e.memory]
  exact ⟨h.effect,h.result⟩

theorem Cursor.affine_ready (h : Cursor l base fast a q 192 s)
    (p : Entry l msg dst base a) (fits : l.fits) (g : AffineSupply l base a)
    (e : Entered .affine base s t) :
    Ready l a.sp (affineBase base) t := by
  have room := p.inputs.room
  have data := h.affine_data e
  have src : t.readReg64 .x0 = l.temp := e.first.trans (congrArg (· + 1416#64) h.slot)
  have dst : t.readReg64 .x1 = savedAt a.sp 288 := e.second.trans h.exit.stack
  have stack : t.sp = savedAt a.sp 288 := e.stack.trans h.exit.stack
  have v : View l a t := ⟨data.1.access,fun r w _ st => data.1.frame r w st⟩
  have bound := room.available
  have align := g.aligned
  have pos := Crypto.HMACSHA256.frame_base_end a.sp 288 (by omega)
  have dest : (savedAt a.sp 288).toNat % 8 = 0 := by
    unfold savedAt
    omega
  refine ⟨⟨room,fits,by decide,by decide⟩,e.pc,src,dst,stack,data.2.canonical,?_,dest,?_,e.live.trans h.exit.live,
    g.install t v e.pc src dst stack⟩

  · rw [State.spAligned,stack,savedAt,
      BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq p.aligned) (by decide)]
    decide
  · rw [e.link];exact g.link

#print axioms Cursor.to_affine
#print axioms Cursor.affine_data
#print axioms Cursor.affine_ready

end Crypto.BlsHashToG2.ARM64.Stages
