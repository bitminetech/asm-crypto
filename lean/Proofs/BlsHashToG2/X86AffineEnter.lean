import Proofs.BlsHashToG2.X86Infinity
import Proofs.BlsHashToG2.X86AffineRun

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsHashToG2Point (savedAt)
open EthLib.Cryptography.Bls (G2)
variable {q : G2}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable [FeatureProfile]
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨hasADX⟩

open Crypto.BlsG2Affine.X86_64.HashCaller (Ready Install)

def affineBase (base : Address) := CallSite.affine.target hasADX base

structure AffineSupply (l : Layout) (base : Address) (auth : Authority) (a : Cpu) : Prop where
  aligned : (a.regs.get .rsp).toNat % 16 = 8

  target : canonical (affineBase base) = true
  link : canonical (base+202#64) = true
  install : ∀ s, View l a s → s.rip = affineBase base →
    s.regs.get .rdi = l.temp → s.regs.get .rsi = savedAt (a.regs.get .rsp) 248 →
    (s.regs.get .rsp) = savedAt (a.regs.get .rsp) 256 → Install (affineBase base) auth s

theorem Cursor.to_affine (h : Cursor l base a q 186 s) (g : AffineSupply l base ra a) :
    Entered hasADX base .affine s (entered hasADX .affine s) :=
  entered_effect .affine h.pc h.exit.live g.target

theorem Cursor.affine_data (h : Cursor l base a q 186 s)
    (room : Space l (a.regs.get .rsp) 3064) (fits : l.fits) (e : Entered hasADX base .affine s t) :
    Hashed l (a.regs.get .rsp) 3064 (byteView a.mem) (byteView t.mem) ∧ Computed l (byteView t.mem) q := by

  have same : BlsXmd.ARM64.Same (byteView s.mem) (byteView t.mem) (BlsG2Double.pointRegion l.temp) :=
    fun p hit => push_frame e room h.exit.stack p
      (fun z => room.scratch p ⟨z,room.valid.inside p (room.valid.temp_inside fits p hit)⟩)
  have v := h.result.canonical.holds.preserve (room.valid.child fits).point same
  refine ⟨⟨byte_retained _ _,fun p w st => (push_frame e room h.exit.stack p st).trans
    (h.effect.frame p w st)⟩,h.result.value,?_,v.canonical⟩
  rw [v.decode_eq]
  exact h.result.point

theorem Cursor.affine_ready (h : Cursor l base a q 186 s)
    (p : Entry l msg dst base hasADX ra a) (fits : l.fits) (g : AffineSupply l base ra a)
    (e : Entered hasADX base .affine s t) :
    Ready l (a.regs.get .rsp) (affineBase base) ra t := by
  have room := p.inputs.room
  have data := h.affine_data room fits e
  have src : t.regs.get .rdi = l.temp := e.first.trans (congrArg (· + 1416#64) h.slot)
  have dst : t.regs.get .rsi = savedAt (a.regs.get .rsp) 248 := e.second.trans h.exit.stack
  have stack : (t.regs.get .rsp) = savedAt (a.regs.get .rsp) 256 :=
    by rw [e.stack,h.exit.stack,savedAt,BitVec.sub_sub];rfl
  have v : View l a t := ⟨data.1.access,fun r w _ st => data.1.frame r w st⟩
  have bound := room.available
  have align := g.aligned
  have pos := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 248 (by omega)
  have dest : (savedAt (a.regs.get .rsp) 248).toNat % 8 = 0 := by
    unfold savedAt
    omega
  refine ⟨⟨room,fits,by decide,by decide⟩,e.pc,src,dst,stack,data.2.canonical,?_,dest,?_,e.live,?_,
    g.install t v e.pc src dst stack⟩

  · have a := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 256 (by omega)
    rw [stack,savedAt]
    omega
  · change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [e.link];exact g.link
  · change (t.regs.get .rsp).toNat + 8 ≤ 2^64
    rw [stack,savedAt]
    have k := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 256 (by omega)
    omega

#print axioms Cursor.to_affine
#print axioms Cursor.affine_data
#print axioms Cursor.affine_ready

end Crypto.BlsHashToG2.X86_64.Stages
