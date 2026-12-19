import Proofs.BlsPairingCheck.Ranges

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (record flip)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMiller (Allows)

/-- A field or point routine reads its source and may write only its
destination and its nested frame. -/
structure Grants (src dst child : Region) (read write : Word → Prop) : Prop where
  input : src.Valid
  output : dst.Valid
  stack : child.Valid
  inputAligned : src.base.toNat % 8 = 0
  outputAligned : dst.base.toNat % 8 = 0
  separate : src.Disjoint dst
  inputStack : src.Disjoint child
  outputStack : dst.Disjoint child
  readInput : Allows read src
  readOutput : Allows read dst
  writeOutput : Allows write dst
  readStack : Allows read child
  writeStack : Allows write child

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

variable {st : Stack} {read write : Word → Prop} {src dst child : Region} {len : Nat}

theorem Access.region (h : Access l s read write) (inside : Within dst l.scratch) :
    Allows read dst ∧ Allows write dst :=
  ⟨fun p hit => h.reads p (.inr (.inr (.inl (inside p hit)))),
   fun p hit => h.writes p (.inr (.inl (inside p hit)))⟩

theorem Access.stack (h : Access l s read write) (inside : Within child s) :
    Allows read child ∧ Allows write child :=
  ⟨fun p hit => h.reads p (.inr (.inr (.inr (inside p hit)))),
   fun p hit => h.writes p (.inr (.inr (inside p hit)))⟩

theorem Access.affine (h : Access l st.full read write) (fit : st.fits) (room : len ≤ st.depth)
    (input : Window src l.input) (output : Window dst l.scratch) :
    Grants src dst (stackRegion st.child len) read write :=
  let child := Stack.child_in fit room
  ⟨input.valid,output.valid,Stack.child_valid fit room,input.aligned,output.aligned,
   input.inside.disjoint output.inside h.frame.inputWork,
   flip (child.disjoint input.inside h.frame.inputStack),
   flip (child.disjoint output.inside h.frame.scratchStack),
   fun p hit => h.reads p (.inl (input.inside p hit)),
   (h.region output.inside).1,(h.region output.inside).2,(h.stack child).1,(h.stack child).2⟩

theorem Access.field (h : Access l st.full read write) (fit : st.fits) (room : len ≤ st.depth)
    (input : Window src l.scratch) (output : Window dst l.scratch) (sep : src.Disjoint dst) :
    Grants src dst (stackRegion st.child len) read write :=
  let child := Stack.child_in fit room
  ⟨input.valid,output.valid,Stack.child_valid fit room,input.aligned,output.aligned,sep,
   flip (child.disjoint input.inside h.frame.scratchStack),
   flip (child.disjoint output.inside h.frame.scratchStack),
   (h.region input.inside).1,(h.region output.inside).1,(h.region output.inside).2,
   (h.stack child).1,(h.stack child).2⟩

theorem Frame.acc_window (v : Frame l s) : Window (record l.work) l.scratch :=
  ⟨v.acc,l.acc_in,v.workAligned⟩

theorem Frame.temp_window (v : Frame l s) : Window (record l.temp) l.scratch :=
  ⟨v.temp,v.temp_in,aligned_plus v.workAligned (by decide : 576%8 = 0)⟩

theorem Access.conj (h : Access l st.full read write) (fit : st.fits) (room : len ≤ st.depth) :
    Grants (record l.temp) (record l.queue) (stackRegion st.child len) read write :=
  h.field fit room h.frame.temp_window h.frame.conjugate h.frame.temp_conjugate

theorem Access.mul (h : Access l st.full read write) (fit : st.fits) (room : len ≤ st.depth) :
    Grants (record l.work) (record l.temp) (stackRegion st.child len) read write ∧
    Grants (record l.queue) (record l.temp) (stackRegion st.child len) read write :=
  ⟨h.field fit room h.frame.acc_window h.frame.temp_window h.frame.acc_temp,
   h.field fit room h.frame.conjugate h.frame.temp_window (flip h.frame.temp_conjugate)⟩

theorem Access.final (h : Access l st.full read write) (fit : st.fits) (room : len ≤ st.depth) :
    Grants (record l.work) (record l.temp) (stackRegion st.child len) read write ∧
    Grants (record l.work) l.exponent (stackRegion st.child len) read write :=
  ⟨(h.mul fit room).1,h.field fit room h.frame.acc_window h.frame.exponent
    (h.frame.acc_before 1152 2888 (by decide) (by decide) (by decide))⟩

#print axioms Access.region
#print axioms Access.stack
#print axioms Access.affine
#print axioms Access.field
#print axioms Frame.acc_window
#print axioms Frame.temp_window
#print axioms Access.conj
#print axioms Access.mul
#print axioms Access.final

end Crypto.BlsPairingCheck
