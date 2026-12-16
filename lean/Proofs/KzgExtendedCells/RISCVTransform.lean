import Proofs.KzgExtendedCells.RISCVLoad
import Proofs.KzgEvalToCoeff.RISCVNested
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.SailPort

theorem Invocation.saves_inside {base : Addr} {s : CPU} (c : Invocation base s)
    (p : Addr) (hit : (saves s).Contains p) : (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 480 + 112 ≤ 592; decide) p hit

structure Launch {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (u : CPU) (tick : Nat) (m : Machine) : Prop where
  h : Handoff base s u
  image : FftImage base s
  board : ScalarBoard m
  state : StateAgrees m u

variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : Machine} (a : Launch c env u tick m)

def Launch.fft : Fft.RISCV64.Call (fftBase base) := by
  refine ⟨u,13,false,m,a.h.pc,a.h.admission c a.image,a.h.separate c,?_,?_,
    fun p hp => env.ram p (a.h.protected_subset c p hp),a.board,a.state⟩
  · rw [a.h.pc];exact a.h.loaded c a.image
  · rw [a.h.pc];exact a.h.placement c a.image

def Launch.Run (events : List (List Access)) (out : CPU) :=
  Fft.RISCV64.Nested.Run (parent := scope base s) a.fft env.schedule tick events out

include a
theorem Launch.pair {t v : CPU} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : Machine} (b : Launch d e v n z)
    (sp : fftFrame s = fftFrame t) (req : args base s = args base t) :
    ∃ x y events, a.Run events x ∧ b.Run events y ∧
      events.length ≤ Fft.RISCV64.instructionBound 13 := by
  have frame : Fft.RISCV64.layoutAt u = Fft.RISCV64.layoutAt v :=
    a.h.stack_eq.trans (sp.trans b.h.stack_eq.symm)
  have inputs : Fft.RISCV64.request u 13 false = Fft.RISCV64.request v 13 false :=
    a.h.request.trans (req.trans b.h.request.symm)
  have pub : Fft.RISCV64.SameCaller a.fft b.fft :=
    ⟨a.h.pc.trans b.h.pc.symm,frame,inputs⟩
  obtain ⟨_,_,events,x,y,cost,rx,ry⟩ := Fft.RISCV64.Nested.paired_local a.fft b.fft pub
  obtain ⟨l,left⟩ := Fft.RISCV64.Nested.run (parent := scope base s) a.fft env.schedule tick env.ram
    (a.h.protected_subset c) (a.h.use c) x rx
  obtain ⟨r,right⟩ := Fft.RISCV64.Nested.run (parent := scope base t) b.fft e.schedule n e.ram
    (b.h.protected_subset d) (b.h.use d) y ry
  exact ⟨l,r,events,left,right,cost⟩

variable {events : List (List Access)} (run : a.Run events out)
include run
theorem Launch.Run.answer :
    words (poly s) out.mem 0 8192 =
      Fft.reference (words (poly s) u.mem 0 8192) (words (table s) u.mem 0 8192) false := by
  have result := run.result.output
  change words (Fft.RISCV64.request u 13 false).state out.mem 0
    (Fft.RISCV64.request u 13 false).n = (Fft.RISCV64.request u 13 false).answer u.mem at result
  rw [a.h.request] at result
  exact result

theorem Launch.Run.keep (p : Addr) (held : (scope base s).protected p)
    (stack : ¬(fftFrame s).area.Contains p) (data : ¬(poly s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept p held (fun hit => ((a.h.owned p).mp hit).elim stack data)

theorem Launch.Run.roots : Prefix out.mem (table s).base 8192 8192 := by
  apply prefix_cells c.tableValid a.h.powers
  intro p hit

  exact run.keep a p (.inr (.inr (.inl hit)))
    (fun f => c.stackTable p ⟨c.fft_inside p f,hit⟩) (fun q => c.tablePoly p ⟨hit,q⟩)

theorem Launch.Run.saved (p : Addr) (hit : (saves s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.keep a p (.inr (.inl (c.saves_inside p hit))) (c.fft_away p hit)
    (fun q => c.stackPoly p ⟨c.saves_inside p hit,q⟩)

theorem Launch.Run.fixed (p : Addr) (hit : fixedRegion base s p) : out.mem.cells p = s.mem.cells p :=
  (run.keep a p (.inl hit) (fun f => c.stackFixed p (c.fft_inside p f) hit)
    (fun q => c.polyFixed p q hit)).trans (a.h.fixed p hit)

theorem Launch.Run.returned :
    out.pc = base + 100#64 ∧ out.reg 2#5 = s.reg 2#5 - 112#64 ∧
    out.reg 10#5 = 0#64 := by
  refine ⟨run.result.pc.trans a.h.link,?_,run.result.status⟩
  exact run.result.stack.trans a.h.stack

end Crypto.Kzg.ExtendedCells.RISCV64
