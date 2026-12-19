import Proofs.BlsHashToG2.X86AffinePair
import Proofs.BlsHashToG2.X86Profiles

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

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable [FeatureProfile]

variable {i : Fin 4}

def encoder (i : Fin 4) : CallSite := (#v[.x0,.x1,.y0,.y1] : Vector CallSite 4)[i.val]
def encodedBase (base : Address) := CallSite.x0.target hasADX base
def encReturn (i : Fin 4) : Nat := (encoder i).offset + 5

structure EncSupply (l : Layout) (base : Address) (auth : Authority) (a : Cpu) : Prop where
  aligned : (a.regs.get .rsp).toNat % 16 = 8

  target : canonical (encodedBase base) = true
  link : ∀ i, canonical (base + BitVec.ofNat 64 (encReturn i)) = true
  install : ∀ (i : Fin 4) s, View l a s → s.rip = encodedBase base →
    s.regs.get .rdi = (chunk (savedAt (a.regs.get .rsp) 248) i).base → s.regs.get .rsi = (chunk l.output i).base →
    (s.regs.get .rsp) = savedAt (a.regs.get .rsp) 256 →
    EncoderInstall hasADX (encodedBase base) auth s

theorem enc_pc (e : Entered hasADX base (encoder i) s t) : t.rip = encodedBase base := by
  rw [e.pc]
  fin_cases i <;> rfl

omit [FeatureProfile] in
theorem enc_arguments (i : Fin 4) (s : Cpu) :
    (encoder i).first s = (chunk (s.regs.get .rsp) i).base ∧
    (encoder i).second s = (chunk (s.regs.get .r13) i).base := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem Writing.ready (w : Writing l base a i.val (encoder i).start s)
    (p : Entry l msg dst base hasADX ra a) (g : EncSupply l base ra a)
    (e : Entered hasADX base (encoder i) s t) :
    EncoderReady hasADX l (a.regs.get .rsp) (encodedBase base) ra i t := by
  have room := p.inputs.room
  have data := w.push room e
  have src := e.first.trans (enc_arguments i s).1
  have dst := e.second.trans (enc_arguments i s).2

  rw [w.exit.stack] at src
  rw [w.output] at dst
  have stack : (t.regs.get .rsp) = savedAt (a.regs.get .rsp) 256 :=
    by rw [e.stack,w.exit.stack,savedAt,BitVec.sub_sub];rfl
  have v : View l a t := packing_view data
  have bound := room.available
  have align := g.aligned
  have pos := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 248 (by omega)
  have source : (savedAt (a.regs.get .rsp) 248).toNat % 8 = 0 := by
    unfold savedAt
    omega
  refine ⟨⟨room,w.packed.fits,by decide,by decide⟩,enc_pc e,src,dst,stack,data.valid i,source,?_,?_,e.live,
    g.install i t v (enc_pc e) src dst stack⟩

  · have k := Crypto.HMACSHA256.frame_base_end (a.regs.get .rsp) 256 (by omega)
    rw [stack,savedAt]
    omega
  · rw [e.link];exact g.link i

#print axioms enc_pc
#print axioms enc_arguments
#print axioms Writing.ready

end Crypto.BlsHashToG2.X86_64.Stages
