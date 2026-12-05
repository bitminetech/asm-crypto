import Proofs.BlsFp2MulFp.ARMInvocation

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp2Mul (fieldRegion pairRegion coefficientAddress coeff_valid coeff_inside)

inductive Window where
  | input (i : Fin 2)
  | scalar
  | output (i : Fin 2)

def Window.base (w : Window) (l : Layout) : Word :=
  match w with
  | .input i => coefficientAddress l.input i
  | .scalar => l.scalar
  | .output i => coefficientAddress l.output i

def _root_.Crypto.BlsFp2MulFp.Site.index : Site → Fin 2
  | .low => 0
  | .high => 1

def Destination (site : Site) : Window := .output site.index
def Left (site : Site) : Window := .input site.index
def Right (_ : Site) : Window := .scalar

theorem field_valid {base : Word} (c : Invocation base) (w : Window) :
    (fieldRegion (w.base (layout c.cpu))).Valid := by
  cases w
  · exact coeff_valid _ c.inputValid _
  · exact c.scalarValid
  · exact coeff_valid _ c.outputValid _

theorem field_in_scope {base : Word} (c : Invocation base) (w : Window) (p : Word)
    (inside : (fieldRegion (w.base (layout c.cpu))).Contains p) :
    (match w with
      | .input _ => pairRegion (layout c.cpu).input
      | .output _ => pairRegion (layout c.cpu).output
      | .scalar => fieldRegion (layout c.cpu).scalar).Contains p := by
  cases w
  · exact coeff_inside _ c.inputValid _ p inside
  · exact inside
  · exact coeff_inside _ c.outputValid _ p inside

theorem spill_disjoint {base : Word} (c : Invocation base) (w : Window) :
    (layout c.cpu).spill.Disjoint (fieldRegion (w.base (layout c.cpu))) := by
  intro p ⟨spilled, touched⟩
  have portion := field_in_scope c w p touched
  have layoutV := layout_valid c
  cases w
  · exact layoutV.spillInput p ⟨spilled, portion⟩
  · exact layoutV.spillScalar p ⟨spilled, portion⟩
  · exact layoutV.spillOutput p ⟨spilled, portion⟩

theorem read_left {base : Word} (c : Invocation base) (s : Site) (p : Word)
    (inside : (fieldRegion ((Left s).base (layout c.cpu))).Contains p) :
    c.cpu.mem.canRead p 1 = true := by
  exact c.readInput p (field_in_scope c (Left s) p inside)

theorem read_right {base : Word} (c : Invocation base) (s : Site) (p : Word)
    (inside : (fieldRegion ((Right s).base (layout c.cpu))).Contains p) :
    c.cpu.mem.canRead p 1 = true := c.readScalar p inside

theorem write_destination {base : Word} (c : Invocation base) (s : Site) (p : Word)
    (inside : (fieldRegion ((Destination s).base (layout c.cpu))).Contains p) :
    c.cpu.mem.canWrite p 1 = true := c.writeOutput p (field_in_scope c (Destination s) p inside)

theorem local_apart (left right : Region) (vl : left.Valid) (vr : right.Valid) (sep : left.Disjoint right) :
    Crypto.BlsFpMul.ARM64.apart left.base left.bytes right.base right.bytes := by
  intro i fits
  exact caller_outside_delta left vl _ (fun hit =>
    sep _ ⟨hit, caller_region_contains_offset right vr i fits⟩)

end Crypto.BlsFp2MulFp.ARM64
