import Proofs.BlsHashToG2.RISCVAffinePair
import Proofs.BlsHashToG2.RISCVEncRun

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


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller (Ready Run Install clip)

variable {i : Fin 4}

def encoder (i : Fin 4) : CallSite := (#v[.x0,.x1,.y0,.y1] : Vector CallSite 4)[i.val]
def encodedBase (base : Address) := base + BitVec.ofInt 64 CallSite.x0.delta
def encReturn (i : Fin 4) : Nat := (encoder i).offset + 4

structure EncSupply (l : Layout) (base : Address) (a : CPU) : Prop where
  aligned : (a.reg 2).toNat % 16 = 0
  link : ∀ i, (base + BitVec.ofNat 64 (encReturn i)).toNat % 2 = 0
  install : ∀ (i : Fin 4) s, View l a s → s.pc = encodedBase base →
    s.reg 10 = (chunk (savedAt (a.reg 2) 304) i).base → s.reg 11 = (chunk l.output i).base →
    (s.reg 2) = savedAt (a.reg 2) 304 →
    Install (encodedBase base) (clip (encodedBase base) s)

theorem enc_pc (e : Entered (encoder i) base s t) : t.pc = encodedBase base := by
  rw [e.pc]
  fin_cases i <;> rfl


theorem enc_arguments (i : Fin 4) (s : CPU) :
    (encoder i).first s = (chunk (s.reg 2) i).base ∧
    (encoder i).second s = (chunk (s.reg 20#5) i).base := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem Writing.ready (w : Writing l base a i.val (encoder i).start s)
    (p : Entry l msg dst base a) (g : EncSupply l base a)
    (e : Entered (encoder i) base s t) :
    Ready l (a.reg 2) (encodedBase base) i t := by
  have room := p.inputs.room
  have data : Packing l (a.reg 2) 3392 304 i.val a.mem t.mem := by
    rw [e.memory];exact w.packed
  have src := e.first.trans (enc_arguments i s).1
  have dst := e.second.trans (enc_arguments i s).2
  change t.reg 10#5 = (chunk (s.reg 2#5) i).base at src
  rw [w.exit.stack] at src
  rw [w.output] at dst
  have stack : (t.reg 2) = savedAt (a.reg 2) 304 :=
    e.stack.trans w.exit.stack
  have v : View l a t := packing_view data
  have bound := room.available
  have align := g.aligned
  have pos := Crypto.HMACSHA256.frame_base_end (a.reg 2) 304 (by omega)
  have source : (savedAt (a.reg 2) 304).toNat % 8 = 0 := by
    unfold savedAt
    omega
  refine ⟨⟨room,w.packed.fits,by decide,by decide⟩,enc_pc e,src,dst,stack,data.valid i,source,?_,?_,
    g.install i t v (enc_pc e) src dst stack⟩

  · change (t.reg 2).toNat % 16 = 0
    rw [stack,savedAt];omega
  · rw [e.link];exact g.link i

#print axioms enc_pc
#print axioms enc_arguments
#print axioms Writing.ready

end Crypto.BlsHashToG2.RISCV64.Stages
