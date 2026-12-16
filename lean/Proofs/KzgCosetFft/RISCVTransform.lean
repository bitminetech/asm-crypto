import Proofs.KzgCosetFft.RISCVLoad
import Proofs.KzgCosetFft.RISCVNested
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Kzg.BatchInverse (words)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.SailPort

open Crypto.RISCV64 (MemorySchedule)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
structure Environment (base : Addr) (s : CPU) where
  schedule : MemorySchedule (scope base s).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base s) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  parentPlacement : ChunkCodePlacement riscvInstructions base s.mem
  ram : ∀ p, (scope base s).protected p → RAMWindow p 1

theorem Invocation.saves_inside {base : Addr} {s : CPU} (c : Invocation base s) :
    ∀ p, (saves s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 256 + 112 ≤ 368;decide)

structure Launch {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (u : CPU) (tick : Nat) (m : Machine) : Prop where
  h : Handoff base s u
  image : FftImage base s
  board : ScalarBoard m
  state : StateAgrees m u

variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : Machine} (a : Launch c env u tick m)

def Launch.fft : Fft.RISCV64.Call (fftBase base) := by
  refine ⟨u,degree s,backward s,m,a.h.pc,a.h.admission c a.image,a.h.separate c,?_,?_,
    fun p hp => env.ram p (a.h.protected_subset c p hp),a.board,a.state⟩
  · rw [a.h.pc];exact a.h.loaded c a.image
  · rw [a.h.pc];exact a.h.placement c a.image

def Launch.Run (events : List (List Access)) (out : CPU) :=
  Fft.RISCV64.Nested.Run (parent := scope base s) a.fft env.schedule tick events out

include a
theorem Launch.pair {t v : CPU} {d : Invocation base t} {e : Environment base t}
    {n : Nat} {z : Machine} (b : Launch d e v n z)
    (sp : fftFrame s = fftFrame t) (req : args s = args t) :
    ∃ x y events, a.Run events x ∧ b.Run events y ∧
      events.length ≤ Fft.RISCV64.instructionBound (degree s) := by
  have frame : Fft.RISCV64.layoutAt u = Fft.RISCV64.layoutAt v :=
    a.h.stack_eq.trans (sp.trans b.h.stack_eq.symm)
  have inputs : Fft.RISCV64.request u (degree s) (backward s) = Fft.RISCV64.request v (degree t) (backward t) :=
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
theorem Launch.Run.output :
    words (poly s) out.mem 0 (args s).n = (args s).answer u.mem := by
  have result := run.result.output
  change words (Fft.RISCV64.request u (degree s) (backward s)).state out.mem 0
    (Fft.RISCV64.request u (degree s) (backward s)).n = (Fft.RISCV64.request u (degree s) (backward s)).answer u.mem at result
  rw [a.h.request] at result
  exact result

theorem Launch.Run.keep (p : Addr) (held : (scope base s).protected p)
    (stack : ¬(fftFrame s).area.Contains p) (data : ¬(poly s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.kept p held (fun hit => ((a.h.owned p).mp hit).elim stack data)

theorem Launch.Run.saved (p : Addr) (hit : (saves s).Contains p) :
    out.mem.cells p = u.mem.cells p :=
  run.keep a p (.inr (.inl (c.saves_inside p hit))) (c.fft_away p hit)
    (fun q => c.stackPoly p ⟨c.saves_inside p hit,q⟩)

theorem Launch.Run.fixed (p : Addr) (hit : fixedRegion base s p) : out.mem.cells p = s.mem.cells p :=
  (run.keep a p (.inl hit) (fun f => c.stackFixed p (c.fft_inside p f) hit)
    (fun q => c.polyFixed p q hit)).trans (a.h.fixed p hit)

theorem Launch.Run.returned :
    out.pc = base + (if backward s then 74#64 else 68#64) ∧ out.reg 2#5 = s.reg 2#5 - 112#64 ∧
    out.reg 10#5 = 0#64 := by
  refine ⟨run.result.pc.trans a.h.link,?_,run.result.status⟩
  exact run.result.stack.trans a.h.stack

end Crypto.Kzg.CosetFft.RISCV64
