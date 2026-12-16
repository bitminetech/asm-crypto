import Proofs.KzgExtendedCells.X86Load
import Proofs.KzgEvalToCoeff.X86Nested
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.X86_64 (Event)

theorem Invocation.outer_saves_inside {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ∀ p, (outerSaves s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 344 + 48 ≤ 392; decide)

structure Launch {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (u : Cpu) (tick : Nat) : Prop where
  h : Handoff profile base s u
  image : FftImage c

variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s} {env : Environment c}
    {tick : Nat} (a : Launch c env u tick)

def Launch.fft : Fft.X86_64.Caller (fftBase base) := a.h.call c a.image

def Launch.Run (events : List Event) (out : Cpu) :=
  Fft.X86_64.Nested.Run (parent := scope profile base s) a.fft env tick events out

include a
theorem Launch.pair {t v : Cpu} {d : Invocation profile base t} {e : Environment d}
    {n : Nat} (b : Launch d e v n)
    (sp : fftFrame s = fftFrame t) (req : args profile base s = args profile base t) :
    ∃ x y events, a.Run events x ∧ b.Run events y ∧
      events.length ≤ Fft.X86_64.instructionBound 13 := by
  have frame : Fft.X86_64.layoutAt u = Fft.X86_64.layoutAt v :=
    a.h.stack_eq.trans (sp.trans b.h.stack_eq.symm)
  have inputs : Fft.X86_64.request u 13 false = Fft.X86_64.request v 13 false :=
    a.h.request.trans (req.trans b.h.request.symm)
  have pub : Fft.X86_64.SameCaller a.fft b.fft :=
    ⟨a.h.pc.trans b.h.pc.symm,frame,inputs,rfl⟩
  obtain ⟨_,_,events,x,y,cost,rx,ry⟩ := Fft.X86_64.local_pair pub a.fft.resources b.fft.resources
  obtain ⟨l,left⟩ := Fft.X86_64.Nested.run (parent := scope profile base s) a.fft env tick
    (a.h.protected_subset c) (a.h.use c) x rx
  obtain ⟨r,right⟩ := Fft.X86_64.Nested.run (parent := scope profile base t) b.fft e n
    (b.h.protected_subset d) (b.h.use d) y ry
  exact ⟨l,r,events,left,right,cost⟩

variable {events : List Event} (run : a.Run events out)
include run
theorem Launch.Run.answer :
    words (poly s) (byteView out.mem) 0 8192 =
      Fft.reference (words (poly s) (byteView u.mem) 0 8192) (words (table s) (byteView u.mem) 0 8192) false := by
  have result := run.result.output
  change words (Fft.X86_64.request u 13 false).state (byteView out.mem) 0
    (Fft.X86_64.request u 13 false).n = (Fft.X86_64.request u 13 false).answer (byteView u.mem) at result
  rw [a.h.request] at result
  exact result

theorem Launch.Run.keep (p : Val) (held : (scope profile base s).protected p)
    (stack : ¬(fftFrame s).area.Contains p) (data : ¬(poly s).Contains p) :
    out.mem.read p = u.mem.read p :=
  run.kept p held (fun hit => ((a.h.owned p).mp hit).elim stack data)

theorem Launch.Run.roots : Prefix (byteView out.mem) (table s).base 8192 8192 := by
  apply prefix_cells c.tableValid a.h.powers
  intro p hit
  apply Crypto.Kzg.FrPow.X86_64.same_cell_of_read
  exact run.keep a p (.inr (.inr (.inl hit)))
    (fun f => c.frameTable p ⟨c.fft_inside p f,hit⟩) (fun q => c.tablePoly p ⟨hit,q⟩)

theorem Launch.Run.saved (p : Val) (hit : (outerSaves s).Contains p) :
    out.mem.read p = u.mem.read p :=
  run.keep a p (.inr (.inl (c.outer_saves_inside p hit))) (c.fft_away p hit)
    (fun q => c.stackPoly p ⟨c.outer_saves_inside p hit,q⟩)

theorem Launch.Run.fixed {r : Region} (l : r ∈ fixedRegions profile base s) (p : Val) (hit : r.Contains p) :
    out.mem.read p = s.mem.read p :=
  (run.keep a p (.inl ⟨_,l,hit⟩) (fun f => c.frameFixed r l p ⟨c.fft_inside p f,hit⟩)
    (fun q => c.polyFixed r l p ⟨q,hit⟩)).trans (a.h.fixed r l p hit)

theorem Launch.Run.returned :
    out.rip = base + 95#64 ∧ out.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    out.ms = none ∧ out.regs.get .rax = 0#64 := by
  refine ⟨run.result.pc.trans a.h.link,?_,run.result.live,run.result.status⟩
  apply run.result.stack.trans
  change u.regs.get .rsp + 8#64 = _
  rw [a.h.stack,childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]

end Crypto.Kzg.ExtendedCells.X86_64
