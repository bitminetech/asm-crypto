import Proofs.BlsHashToG2.RISCVInfinity
import Proofs.BlsHashToG2.RISCVAffineRun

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
open EthLib.Cryptography.Bls (G2)
variable {q : G2}
variable {sc : BorrowScope}

open Crypto.BlsG2Affine.RISCV64.HashCaller (Ready Install)

def affineBase (base : Address) := base + BitVec.ofInt 64 CallSite.affine.delta

structure AffineSupply (l : Layout) (base : Address) (sc : BorrowScope) (a : CPU) : Prop where
  aligned : (a.reg 2).toNat % 16 = 0
  link : (base+116#64).toNat % 2 = 0
  install : ∀ s, View l a s → s.pc = affineBase base →
    s.reg 10 = l.temp → s.reg 11 = savedAt (a.reg 2) 304 →
    (s.reg 2) = savedAt (a.reg 2) 304 → Install (affineBase base) sc s

theorem to_affine :
    Entered .affine base s (entered .affine base s) :=
  entered_effect .affine base s

theorem Cursor.affine_data (h : Cursor l base a q 106 s)
    (e : Entered .affine base s t) :
    Hashed l (a.reg 2) 3392 a.mem t.mem ∧ Computed l t.mem q := by
  rw [e.memory]
  exact ⟨h.effect,h.result⟩

theorem Cursor.affine_ready (h : Cursor l base a q 106 s)
    (p : Entry l msg dst base a) (fits : l.fits) (g : AffineSupply l base sc a)
    (e : Entered .affine base s t) :
    Ready l (a.reg 2) (affineBase base) sc t := by
  have room := p.inputs.room
  have data := h.affine_data e
  have src : t.reg 10 = l.temp := e.first.trans (congrArg (· + 1416#64) h.slot)
  have dst : t.reg 11 = savedAt (a.reg 2) 304 := e.second.trans h.exit.stack
  have stack : (t.reg 2) = savedAt (a.reg 2) 304 := e.stack.trans h.exit.stack
  have v : View l a t := ⟨data.1.access,fun r w _ st => data.1.frame r w st⟩
  have bound := room.available
  have align := g.aligned
  have pos := Crypto.HMACSHA256.frame_base_end (a.reg 2) 304 (by omega)
  have dest : (savedAt (a.reg 2) 304).toNat % 8 = 0 := by
    unfold savedAt
    omega
  refine ⟨⟨room,fits,by decide,by decide⟩,e.pc,src,dst,stack,data.2.canonical,?_,dest,?_,
    g.install t v e.pc src dst stack⟩

  · change (t.reg 2).toNat % 16 = 0
    rw [stack,savedAt];omega
  · change (t.reg 1#5).toNat % 2 = 0
    rw [e.link];exact g.link

#print axioms to_affine
#print axioms Cursor.affine_data
#print axioms Cursor.affine_ready

end Crypto.BlsHashToG2.RISCV64.Stages
