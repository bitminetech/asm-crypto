import Proofs.KzgExtendedCells.ARMLoad
import Proofs.KzgEvalToCoeff.ARMNested
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.ARM64.Imported (InstructionObservation)

structure Launch {base : Word} {s : State} (c : Invocation base s) (env : Environment base s)
    (u : State) (tick : Nat) (m : BitVec 32) : Prop where
  h : Handoff base s u
  image : FftImage base s

variable {base : Word} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : BitVec 32} (a : Launch c env u tick m)

def Launch.fft : Fft.ARM64.Call (fftBase base) := a.h.call c a.image

def Launch.Run (events : List InstructionObservation) (out : State) :=
  Fft.ARM64.Nested.Run (parent := scope base s) a.fft env tick m events out

include a
theorem Launch.pair {t v : State} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : BitVec 32} (b : Launch d e v n z)
    (sp : fftFrame s = fftFrame t) (req : args base s = args base t) :
    ∃ x y events, a.Run events x ∧ b.Run events y ∧
      events.length ≤ Fft.ARM64.instructionBound 13 := by
  have frame : Fft.ARM64.layoutAt u = Fft.ARM64.layoutAt v :=
    a.h.stack_eq.trans (sp.trans b.h.stack_eq.symm)
  have inputs : Fft.ARM64.request u 13 false = Fft.ARM64.request v 13 false :=
    a.h.request.trans (req.trans b.h.request.symm)
  have pub : Fft.ARM64.SameCaller a.fft b.fft :=
    ⟨⟨a.h.pc.trans b.h.pc.symm,frame,inputs⟩,a.h.link.trans b.h.link.symm⟩
  obtain ⟨_,_,events,x,y,cost,rx,ry⟩ := Fft.ARM64.Nested.paired_local a.fft b.fft pub
  obtain ⟨l,left⟩ := Fft.ARM64.Nested.run (parent := scope base s) a.fft env tick m
    (a.h.protected_subset c) (a.h.use c) x rx
  obtain ⟨r,right⟩ := Fft.ARM64.Nested.run (parent := scope base t) b.fft e n z
    (b.h.protected_subset d) (b.h.use d) y ry
  exact ⟨l,r,events,left,right,cost⟩

variable {events : List InstructionObservation} (run : a.Run events out)
include run
theorem Launch.Run.answer :
    words (poly s) out.mem 0 8192 =
      Fft.reference (words (poly s) u.mem 0 8192) (words (table s) u.mem 0 8192) false := by
  have result := run.result.output
  change words (Fft.ARM64.request u 13 false).state out.mem 0
    (Fft.ARM64.request u 13 false).n = (Fft.ARM64.request u 13 false).answer u.mem at result
  rw [a.h.request] at result
  exact result

theorem Launch.Run.keep (p : Word) (held : (scope base s).protected p)
    (stack : ¬(fftFrame s).area.Contains p) (data : ¬(poly s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept p held (fun hit => ((a.h.owned p).mp hit).elim stack data)

theorem Launch.Run.roots : Prefix out.mem (table s).base 8192 8192 := by
  apply prefix_cells c.tableValid a.h.powers
  intro p hit

  exact run.keep a p (.inr (.inr (.inl hit)))
    (fun f => c.stackTable p ⟨c.fft_inside p f,hit⟩) (fun q => c.tablePoly p ⟨hit,q⟩)

theorem Launch.Run.saved (p : Word) (hit : (savedArea s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.keep a p (.inr (.inl (c.saved_inside p hit))) (c.fft_away p hit)
    (fun q => c.stackPoly p ⟨c.saved_inside p hit,q⟩)

theorem Launch.Run.fixed {r : Region} (l : r ∈ fixedRegions base s) (p : Word) (hit : r.Contains p) :
    out.mem.cells p = s.mem.cells p :=
  (run.keep a p (.inl ⟨_,l,hit⟩) (fun f => c.stackFixed r l p ⟨c.fft_inside p f,hit⟩)
    (fun q => c.polyFixed r l p ⟨q,hit⟩)).trans (a.h.fixed r l p hit)

theorem Launch.Run.returned :
    out.pc = base + 116#64 ∧ out.sp = localStack s ∧
    out.status = .Running ∧ out.readReg64 .x0 = 0#64 := by
  refine ⟨run.result.pc.trans a.h.link,?_,run.result.live,run.result.status⟩
  exact run.result.stackRestored.trans a.h.stack

end Crypto.Kzg.ExtendedCells.ARM64
