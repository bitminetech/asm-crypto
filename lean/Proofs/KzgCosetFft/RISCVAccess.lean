import Proofs.KzgCosetFft.RISCVGuard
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
variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : Handoff base s u)

include c h

theorem Handoff.layout : Layout (ctx s u).req (ctx s u).frame := by
  rw [(h.context ).2.1,(h.context ).2.2]
  exact c.fft_layout

theorem Handoff.valid_inputs : (ctx s u).req.Inputs (Fft.RISCV64.view (ctx s u).entry) := by
  rw [(h.context ).2.1]
  change (args s).Inputs (restrictMem (fftScope s u) u.mem)
  have a := h.inputs
  exact ⟨(restricted_read64 _ _ _).trans a.size,(restricted_read64 _ _ _).trans a.direction,
    clip_canonical _ a.data,clip_canonical _ a.roots⟩

theorem Handoff.constant {r : Region} (l : r ∈ constants base s) : Fft.RISCV64.Fixed (ctx s u) r := by
  refine ⟨c.poolValid _ l,?_,?_⟩
  · rw [(h.context ).2.2]
    intro p hit
    exact c.stackFixed p (c.fft_inside p hit.1) (.inr (.inr (.inr ⟨_,l,hit.2⟩)))
  · rw [(h.context ).2.1]
    intro p hit q
    exact c.polyFixed p hit (.inr (.inr (.inr ⟨_,l,q⟩)))

theorem Handoff.reverse_fixed : Fft.RISCV64.Fixed (ctx s u) (reversalRegion base) := by
  refine ⟨c.reversalValid,?_,?_⟩
  · rw [(h.context ).2.2]
    exact fun p hit => c.stackFixed p (c.fft_inside p hit.1) (.inr (.inl hit.2))
  · rw [(h.context ).2.1]
    exact fun p hit q => c.polyFixed p hit (.inr (.inl q))

theorem Handoff.can_read (p : Addr) (hit : (fftScope s u).protected p) (grant : s.mem.canRead p 1 = true) :
    (ctx s u).entry.mem.canRead p 1 = true :=
  restrict_byte_read hit (h.read p (h.protected_subset c p hit) grant)

theorem Handoff.can_write (p : Addr) (hit : (fftScope s u).exclusive p) :
    (ctx s u).entry.mem.canWrite p 1 = true := by
  apply restrict_byte_write hit
  apply h.write p (.inr (h.use c p hit))
  rcases h.use c p hit with f | d
  · exact c.stackWrite p f
  · exact c.polyWrite p d

theorem Handoff.available (p : Addr) (hit : Fft.available (ctx s u).req (ctx s u).frame p) :
    (ctx s u).entry.mem.canRead p 1 = true := by
  apply h.can_read c p
  · rcases hit with (fixed | data) | stack
    · exact .inl (.inr (.inl fixed))
    · exact .inr (.inr data)
    · exact .inr (.inl stack)
  · rw [(h.context ).2.1,(h.context ).2.2] at hit
    rcases hit with ((tab | n | f) | data) | stack
    · exact c.tableRead p tab
    · exact c.poolRead _ order_listed p n
    · exact c.poolRead _ flag_listed p f
    · exact c.polyRead p data
    · exact c.stackRead p (c.fft_inside p stack)

theorem Handoff.writable (p : Addr) (hit : (ctx s u).frame.area.Contains p ∨ (ctx s u).req.writable p) :
    (ctx s u).entry.mem.canWrite p 1 = true :=
  h.can_write c p hit

end Crypto.Kzg.CosetFft.RISCV64
