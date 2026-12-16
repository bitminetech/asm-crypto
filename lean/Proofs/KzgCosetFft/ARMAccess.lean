import Proofs.KzgCosetFft.ARMGuard
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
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
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

private theorem clip_canonical {r : Region} {m : Arm64.Memory} {n : Nat} (sc : BorrowScope)
    (h : Canonical r m n) : Canonical r (restrictMem sc m) n := by
  intro i hi
  simpa only [cells,residue,Crypto.P256.ModAdd.ARM64.readLimbs,Crypto.P256.ModAdd.ARM64.wordAt,
    restricted_read64] using h i hi
variable {base : Word} {s u : State} (c : Invocation base s) (h : Handoff base s u)

include c h

theorem Handoff.layout : Layout (ctx base s u).req (ctx base s u).frame := by
  rw [(h.context ).2.1,(h.context ).2.2]
  exact c.fft_layout

theorem Handoff.valid_inputs : (ctx base s u).req.Inputs (Fft.ARM64.view (ctx base s u).entry) := by
  rw [(h.context ).2.1]
  change (args s).Inputs (restrictMem (fftScope base s u) u.mem)
  have a := h.inputs
  exact ⟨(restricted_read64 _ _ _).trans a.size,(restricted_read64 _ _ _).trans a.direction,
    clip_canonical _ a.data,clip_canonical _ a.roots⟩

theorem Handoff.constant {r : Region} (l : r ∈ fixedRegions base s) : Fft.ARM64.Fixed (ctx base s u) r := by
  refine ⟨c.fixedValid _ l,?_,?_⟩
  · rw [(h.context ).2.2]
    intro p hit
    exact c.stackFixed r l p ⟨c.fft_inside p hit.1,hit.2⟩
  · rw [(h.context ).2.1]
    intro p hit q
    exact c.polyFixed r l p ⟨hit,q⟩

theorem Handoff.write_byte (p : Word) (held : (scope base s).protected p)
    (initial : s.mem.canWrite p 1 = true) : u.mem.canWrite p 1 = true := by
  simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.perm p held] using initial

theorem Handoff.can_read (p : Word) (hit : (fftScope base s u).protected p) (grant : s.mem.canRead p 1 = true) :
    (ctx base s u).entry.mem.canRead p 1 = true :=
  restrict_byte_read hit (h.read p (h.protected_subset c p hit) grant)

theorem Handoff.can_write (p : Word) (hit : (fftScope base s u).exclusive p) :
    (ctx base s u).entry.mem.canWrite p 1 = true := by
  apply restrict_byte_write hit
  apply h.write_byte c p (.inr (h.use c p hit))
  rcases h.use c p hit with f | d
  · exact c.stackWrite p f
  · exact c.polyWrite p d

theorem Handoff.available (p : Word) (hit : Fft.available (ctx base s u).req (ctx base s u).frame p) :
    (ctx base s u).entry.mem.canRead p 1 = true := by
  apply h.can_read c p
  · rcases hit with (fixed | data) | stack
    · exact .inl (.inl fixed)
    · exact .inr (.inr data)
    · exact .inr (.inl stack)
  · rw [(h.context ).2.1,(h.context ).2.2] at hit
    rcases hit with ((tab | n | f) | data) | stack
    · exact c.tableRead p tab
    · exact c.fixedRead _ order_listed p n
    · exact c.fixedRead _ flag_listed p f
    · exact c.polyRead p data
    · exact c.stackRead p (c.fft_inside p stack)

theorem Handoff.writable (p : Word) (hit : (ctx base s u).frame.area.Contains p ∨ (ctx base s u).req.writable p) :
    (ctx base s u).entry.mem.canWrite p 1 = true :=
  h.can_write c p hit

end Crypto.Kzg.CosetFft.ARM64
