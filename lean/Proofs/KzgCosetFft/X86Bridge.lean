import Proofs.KzgCosetFft.X86Edges
import Proofs.KzgCosetFft.X86ShiftRun
import Proofs.KzgCosetFft.Composition

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
namespace Crypto.Kzg.CosetFft.X86_64
open Crypto.Kzg.Fft (Request Canonical)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
private theorem scheduled_platform {Image : Type} {code : Family Image} {authority : Authority}
    {borrow : BorrowScope} {env : Crypto.X86_64.Environment borrow} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule code authority env tick s events out) : platformState out = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (code.platform form _ live)

private theorem abi_of_platform {s t : Cpu} (h : platformState s = platformState t) :
    abiPlatform s = abiPlatform t :=
  congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) h


open Crypto.X86_64 (byteView MemoryEffect read64_write64 byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
theorem Invocation.wrapper_held {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    (site : Unit) (j : Nat) (inside : j < Crypto.Keccak256.byteLength ((family profile base).bytes site)) :
    (scope profile base s).protected ((family profile base).address site + BitVec.ofNat 64 j) := by
  cases site
  have valid := c.fixedValid (codeRegion profile base) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
    Crypto.ARM64.Imported.caller_region_contains_offset _ valid j inside⟩

theorem Invocation.saved_not_link {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {p : Val}
    (inside : (outerSaves s).Contains p) : ¬(childLink s).Contains p := by
  intro link
  exact regionSlices_disjoint (frame s) 208 8 224 48 c.frame_valid (by decide)
    (by change 224 + 48 ≤ 272; decide) p ⟨link, inside⟩


abbrev Trace := List Event
variable {profile : Profile} {base : Val} {s u v out : Cpu} {c : Invocation profile base s}
    {env : Environment c} {tick : Nat} {obs : Trace}

def Allowed (profile : Profile) (base : Val) (s : Cpu) (es : Trace) :=
  ∀ e ∈ es, CallAccess (scope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)

structure Step {profile : Profile} {base : Val} {s : Cpu} {c : Invocation profile base s} (env : Environment c)
    (tick : Nat) (u : Cpu) (events : Trace) (out : Cpu) : Prop where
  path : LinkedSchedule (family profile base) c.authority env tick u events out
  access : Allowed profile base s events

theorem Step.platform (run : Step (c := c) env tick u obs out) : abiPlatform out = abiPlatform u :=
  abi_of_platform (scheduled_platform run.path)

theorem move (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (serial : LinkedReplay (family profile base) c.authority u obs v) :
    ∃ m, Step (c := c) env tick u obs {v with mem := m} ∧ KeepsBorrowed (scope profile base s) v.mem.read m.read := by
  obtain ⟨m,ran,cells⟩ := serial.scheduled env c.permissions c.wrapper_held tick u.mem (KeepsBorrowed.refl _ _)
  have init : ({u with mem := u.mem} : Cpu) = u := by cases u;rfl
  exact ⟨m,⟨Eq.mp (congrArg (fun init => LinkedSchedule (family profile base) c.authority env tick init obs
    {v with mem := m}) init) ran,serial.borrowed_accesses c.permissions⟩,cells⟩

structure Stable (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  live : u.ms = none
  platform : abiPlatform u = abiPlatform s
  saved : ∀ p, (outerSaves s).Contains p → u.mem.read p = (framed s).mem.read p
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p

theorem Stable.shared (h : Stable profile base s u) :
    ∀ p, (args s).shared p → (byteView u.mem).cells p = (byteView s.mem).cells p := by
  rintro p (t | n | f)
  · exact same_cell_of_read (h.fixed _ table_listed p t)
  · exact same_cell_of_read (h.fixed _ order_listed p n)
  · exact same_cell_of_read (h.fixed _ flag_listed p f)

theorem Stable.through (h : Stable profile base s u) (c : Invocation profile base s)
    {env : Environment c} (run : Step (c := c) env tick u obs out)
    (live : out.ms = none) (cells : KeepsBorrowed (scope profile base s) v.mem.read out.mem.read)
    (value : Val) (mem : v.mem = u.mem.writeSize .q (childStack s) value) :
    Stable profile base s out ∧ SameData (args s) (byteView u.mem) (byteView out.mem) ∧
    out.mem.readSize .q (childStack s) = value := by
  rw [mem] at cells
  have valid : (childLink s).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 208+8 ≤ 272;decide)
  have same (p : Val) (held : (scope profile base s).protected p) (off : ¬(childLink s).Contains p) :
      out.mem.read p = u.mem.read p := by
    apply (cells p held).trans
    apply (MemoryEffect.write .q (childStack s) value).frame
    rintro ⟨j,hj,rfl⟩
    apply off
    rw [← child_link_base]
    exact caller_region_contains_offset _ valid _ hj
  refine ⟨⟨live,run.platform.trans h.platform,?_,?_⟩,?_,?_⟩
  · exact fun p hit => (same p (.inr (.inl (c.outer_saves_inside p hit))) (c.saved_not_link hit)).trans (h.saved p hit)
  · exact fun r l p hit => (same p (.inl ⟨_,l,hit⟩)
      (fun link => c.frameFixed _ l p ⟨c.link_in_frame p link,hit⟩)).trans (h.fixed _ l p hit)
  · exact fun p hit => same_cell_of_read (same p (.inr (.inr hit))
      (fun link => c.stackPoly p ⟨c.link_in_frame p link,hit⟩))
  · refine Eq.trans ?_ (read64_write64 u.mem (childStack s) value)
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro j
    apply same_cell_of_read
    apply cells
    apply Or.inr
    apply Or.inl
    apply c.link_in_frame
    rw [← child_link_base]
    exact caller_region_contains_offset _ valid _ j.isLt

end Crypto.Kzg.CosetFft.X86_64
