import Proofs.BlsPairingCheck.Access

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (record flip)
variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

structure Window (r outer : Region) : Prop where
  valid : r.Valid
  inside : Within r outer
  aligned : r.base.toNat % 8 = 0

theorem Window.part {r outer : Region} (h : Window r outer) (offset width : Nat)
    (fit : offset + width ≤ r.bytes) (pos : 0 < width) (aligned : offset%8 = 0) :
    Window (slice r offset width) outer :=
  ⟨slice_valid r offset width h.valid fit pos,
   fun p x => h.inside p (slice_inside r offset width h.valid fit pos p x),
   aligned_plus h.aligned aligned⟩

theorem Frame.input_window (v : Frame l s) (hi : i < l.count) :
    Window (l.entry i) l.input :=
  ⟨v.entry hi,v.inside hi,v.current_aligned i⟩

theorem Frame.row_window (v : Frame l s) (hk : k < 4) :
    Window (record (l.row k)) l.scratch :=
  ⟨v.row hk,v.row_in hk,v.row_aligned k⟩

theorem Frame.work_window (v : Frame l s) : Window l.scratch l.scratch :=
  ⟨v.scratch,fun _ h => h,v.workAligned⟩

def Layout.g1Source (l : Layout) (i : Nat) : Region := ⟨l.current i,144⟩

theorem Frame.g1Source (v : Frame l s) (h : i < l.count) :
    Window (l.g1Source i) l.input := by
  have z := (v.input_window h).part 0 144 (by change _ ≤ 432;decide) (by decide) (by decide)
  simpa only [Layout.g1Source,Layout.entry,slice,BitVec.add_zero] using z

def Layout.g2Source (l : Layout) (i : Nat) : Region := ⟨l.current i + 144#64,288⟩

theorem Frame.g2Source (v : Frame l s) (h : i < l.count) :
    Window (l.g2Source i) l.input := by
  have z := (v.input_window h).part 144 288 (by change _ ≤ 432;decide) (by decide) (by decide)
  exact z

def Layout.g1Dest (l : Layout) (k : Nat) : Region := ⟨l.row k + 192#64,96⟩

theorem Frame.g1Dest (v : Frame l s) (h : k < 4) :
    Window (l.g1Dest k) l.scratch := by
  have z := (v.row_window h).part 192 96 (by change _ ≤ 576;decide) (by decide) (by decide)
  exact z

def Layout.g2Dest (l : Layout) (k : Nat) : Region := ⟨l.row k,192⟩

theorem Frame.g2Dest (v : Frame l s) (h : k < 4) :
    Window (l.g2Dest k) l.scratch := by
  have z := (v.row_window h).part 0 192 (by change _ ≤ 576;decide) (by decide) (by decide)
  simpa only [Layout.g2Dest,record,slice,BitVec.add_zero] using z

def Layout.conjugate (l : Layout) : Region := ⟨l.work + 1152#64,576⟩

theorem Frame.conjugate (v : Frame l s) :
    Window (l.conjugate) l.scratch := by
  have z := (v.work_window).part 1152 576 (by change _ ≤ 4608;decide) (by decide) (by decide)
  exact z

def Layout.exponent (l : Layout) : Region := ⟨l.work + 1152#64,2888⟩

theorem Frame.exponent (v : Frame l s) :
    Window (l.exponent) l.scratch := by
  have z := (v.work_window).part 1152 2888 (by change _ ≤ 4608;decide) (by decide) (by decide)
  exact z

theorem Frame.affine_disjoint (v : Frame l s) (hk : k < 4) :
    (l.g2Dest k).Disjoint (l.g1Dest k) := by
  have z := slices_disjoint (record (l.row k)) 0 192 192 96 (v.row hk)
    (by decide) (by change _ ≤ 576;decide) (by decide) (by decide)
  simpa only [slice,record,Layout.g2Dest,Layout.g1Dest,BitVec.add_zero] using z

theorem Frame.temp_exponent (v : Frame l s) :
    (record l.temp).Disjoint l.exponent :=
  slices_disjoint l.scratch 576 576 1152 2888 v.scratch
    (by decide) (by change _ ≤ 4608;decide) (by decide) (by decide)

theorem Frame.temp_conjugate (v : Frame l s) :
    (record l.temp).Disjoint l.conjugate :=
  slices_disjoint l.scratch 576 576 1152 576 v.scratch
    (by decide) (by change _ ≤ 4608;decide) (by decide) (by decide)

theorem Frame.acc_temp (v : Frame l s) : (record l.work).Disjoint (record l.temp) :=
  v.acc_before 576 576 (by decide) (by decide) (by decide)

theorem Frame.acc_conjugate (v : Frame l s) : (record l.work).Disjoint l.conjugate :=
  v.acc_before 1152 576 (by decide) (by decide) (by decide)

#print axioms Window.part
#print axioms Frame.input_window
#print axioms Frame.row_window
#print axioms Frame.work_window
#print axioms Frame.g1Source
#print axioms Frame.g2Source
#print axioms Frame.g1Dest
#print axioms Frame.g2Dest
#print axioms Frame.conjugate
#print axioms Frame.exponent
#print axioms Frame.affine_disjoint
#print axioms Frame.temp_exponent
#print axioms Frame.temp_conjugate
#print axioms Frame.acc_temp
#print axioms Frame.acc_conjugate

end Crypto.BlsPairingCheck
