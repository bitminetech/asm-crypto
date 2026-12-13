import Proofs.BlsFp2SquareStandard.ARMInvocation

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp2Mul (fieldRegion pairRegion temporaryRegion coefficientAddress coeff_valid coeff_inside)

inductive Window where
  | input (i : Fin 2)
  | scratch (i : Fin 4)
  | output (i : Fin 2)

def Window.base (w : Window) (l : Layout) : Word :=
  match w with
  | .input i => coefficientAddress l.input i
  | .scratch i => scratchAddress l i
  | .output i => coefficientAddress l.output i

def Destination : Site → Window
  | .sum => .scratch 0 | .difference => .scratch 1 | .cross => .scratch 2
  | .real => .output 0 | .imaginary => .output 1

def Left : Site → Window
  | .sum | .difference | .cross => .input 0
  | .real => .scratch 0 | .imaginary => .scratch 2

def Right : Site → Window
  | .sum | .difference | .cross => .input 1
  | .real => .scratch 1 | .imaginary => .scratch 2

theorem actual_windows (l : Layout) (s : Site) :
    l.resolve s.arguments.result = (Destination s).base l ∧
    l.resolve s.arguments.left = (Left s).base l ∧ l.resolve s.arguments.right = (Right s).base l := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

theorem field_valid {base : Word} (c : LocalInvocation base) (w : Window) :
    (fieldRegion (w.base (layout c.cpu))).Valid := by
  cases w
  · exact coeff_valid _ c.inputValid _
  · exact Crypto.BlsFp2Mul.slot_valid (layout_valid c).asMul _
  · exact coeff_valid _ c.outputValid _

theorem field_in_scope {base : Word} (c : LocalInvocation base) (w : Window) (p : Word)
    (inside : (fieldRegion (w.base (layout c.cpu))).Contains p) :
    (match w with
      | .input _ => pairRegion (layout c.cpu).input
      | .output _ => pairRegion (layout c.cpu).output
      | .scratch _ => temporaryRegion (layout c.cpu).scratch).Contains p := by
  cases w
  · exact coeff_inside _ c.inputValid _ p inside
  · exact Crypto.BlsFp2Mul.slot_inside (layout_valid c).asMul _ p inside
  · exact coeff_inside _ c.outputValid _ p inside

theorem spill_disjoint {base : Word} (c : LocalInvocation base) (w : Window) :
    (layout c.cpu).leafSpill.Disjoint (fieldRegion (w.base (layout c.cpu))) := by
  intro p ⟨spilled, touched⟩
  have portion := field_in_scope c w p touched
  have layoutV := layout_valid c
  cases w
  · exact layoutV.spillInput p ⟨spilled, portion⟩
  · exact layoutV.spillScratch p ⟨spilled, portion⟩
  · exact layoutV.spillOutput p ⟨spilled, portion⟩

theorem read_left {base : Word} (c : LocalInvocation base) (s : Site) (p : Word)
    (inside : (fieldRegion ((Left s).base (layout c.cpu))).Contains p) :
    c.cpu.mem.canRead p 1 = true := by
  cases s
  · exact c.readInput p (field_in_scope c (.input 0) p inside)
  · exact c.readInput p (field_in_scope c (.input 0) p inside)
  · exact c.readInput p (field_in_scope c (.input 0) p inside)
  · exact c.readStack p (scratch_inside c p (field_in_scope c (.scratch 0) p inside))
  · exact c.readStack p (scratch_inside c p (field_in_scope c (.scratch 2) p inside))

theorem read_right {base : Word} (c : LocalInvocation base) (s : Site) (p : Word)
    (inside : (fieldRegion ((Right s).base (layout c.cpu))).Contains p) :
    c.cpu.mem.canRead p 1 = true := by
  cases s
  · exact c.readInput p (field_in_scope c (.input 1) p inside)
  · exact c.readInput p (field_in_scope c (.input 1) p inside)
  · exact c.readInput p (field_in_scope c (.input 1) p inside)
  · exact c.readStack p (scratch_inside c p (field_in_scope c (.scratch 1) p inside))
  · exact c.readStack p (scratch_inside c p (field_in_scope c (.scratch 2) p inside))

theorem write_destination {base : Word} (c : LocalInvocation base) (s : Site) (p : Word)
    (inside : (fieldRegion ((Destination s).base (layout c.cpu))).Contains p) :
    c.cpu.mem.canWrite p 1 = true := by
  cases s
  · exact c.writeStack p (scratch_inside c p (field_in_scope c (.scratch 0) p inside))
  · exact c.writeStack p (scratch_inside c p (field_in_scope c (.scratch 1) p inside))
  · exact c.writeStack p (scratch_inside c p (field_in_scope c (.scratch 2) p inside))
  · exact c.writeOutput p (field_in_scope c (.output 0) p inside)
  · exact c.writeOutput p (field_in_scope c (.output 1) p inside)

theorem local_apart (left right : Region) (vl : left.Valid) (vr : right.Valid) (sep : left.Disjoint right) :
    Crypto.BlsFpMul.ARM64.apart left.base left.bytes right.base right.bytes := by
  intro i fits
  exact caller_outside_delta left vl _ (fun hit =>
    sep _ ⟨hit, caller_region_contains_offset right vr i fits⟩)

end Crypto.BlsFp2SquareStandard.ARM64
