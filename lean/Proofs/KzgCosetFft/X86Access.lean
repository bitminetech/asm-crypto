import Proofs.KzgCosetFft.X86Guard
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.Kzg.Fft (Canonical cells)
open Crypto.Kzg.BatchInverse (residue)
variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : Handoff profile base s u)

include c h

theorem Handoff.layout : Layout (ctx profile s u c.authority).req (ctx profile s u c.authority).frame := by
  rw [(h.context (auth := c.authority)).2.1,(h.context (auth := c.authority)).2.2]
  exact c.fft_layout

theorem Handoff.valid_inputs : (ctx profile s u c.authority).req.Inputs (Fft.X86_64.view (ctx profile s u c.authority).entry) := by
  rw [(h.context (auth := c.authority)).2.1]
  exact h.inputs

theorem Handoff.constant {r : Region} (l : r ∈ fixedRegions profile base s) : Fft.X86_64.Fixed (ctx profile s u c.authority) r := by
  refine ⟨c.fixedValid _ l,?_,?_⟩
  · rw [(h.context (auth := c.authority)).2.2]
    intro p hit
    exact c.frameFixed r l p ⟨c.fft_inside p hit.1,hit.2⟩
  · rw [(h.context (auth := c.authority)).2.1]
    intro p hit q
    exact c.polyFixed r l p ⟨hit,q⟩

theorem Handoff.can_read (p : Val) (hit : (fftScope profile s u).protected p) :
    canonical p = true ∧ (ctx profile s u c.authority).auth.readable p :=
  ⟨(c.readable p (h.protected_subset c p hit)).1,hit⟩

theorem Handoff.can_write (p : Val) (hit : (fftScope profile s u).exclusive p) :
    canonical p = true ∧ (ctx profile s u c.authority).auth.writable p :=
  ⟨(c.writable p (h.use c p hit)).1,hit⟩

theorem Handoff.available (p : Val) (hit : Fft.available (ctx profile s u c.authority).req (ctx profile s u c.authority).frame p) :
    canonical p = true ∧ (ctx profile s u c.authority).auth.readable p := by
  apply h.can_read c p
  · rcases hit with (fixed | data) | stack
    · exact .inl (.inl fixed)
    · exact .inr (.inr data)
    · exact .inr (.inl stack)

theorem Handoff.writable (p : Val) (hit : (ctx profile s u c.authority).frame.area.Contains p ∨ (ctx profile s u c.authority).req.writable p) :
    canonical p = true ∧ (ctx profile s u c.authority).auth.writable p :=
  h.can_write c p hit

end Crypto.Kzg.CosetFft.X86_64
