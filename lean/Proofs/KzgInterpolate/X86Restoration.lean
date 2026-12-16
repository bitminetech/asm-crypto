import Proofs.KzgInterpolate.X86ReversalRun
import Proofs.HMACSHA256.X86FrameMemory

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word)
open Crypto.X86_64 (Event MemoryEffect savedReg byteView_read64)
open Crypto.Kzg.FrInverse.X86_64 (framed)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.KzgBitReversal.X86_64 (callScope)

def outerSaves (s : Cpu) := regionSlice (frame s) 344 48

theorem outer_saves_base (s : Cpu) : (outerSaves s).base = savedBase s := by
  unfold outerSaves frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.outer_saves_valid {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) : (outerSaves s).Valid :=
  regionSlice_valid _ _ _ c.frame_valid (by change 344 + 48 ≤ 392; decide)

theorem Invocation.outer_saves_inside {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    ∀ p, (outerSaves s).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 344 + 48 ≤ 392; decide)

theorem Invocation.saved_not_link {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {p : Val}
    (inside : (outerSaves s).Contains p) : ¬(childLink s).Contains p := by
  intro link
  exact regionSlices_disjoint (frame s) 328 8 344 48 c.frame_valid (by decide)
    (by change 344 + 48 ≤ 392; decide) p ⟨link, inside⟩

theorem Invocation.entry_saved {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {p : Val}
    (inside : (outerSaves s).Contains p) : (rootEntry profile base s).mem.read p = (framed s).mem.read p := by
  rw [c.root_entry_exact]
  change ((framed s).mem.writeSize .q (childStack s) (base + 38#64)).read p = _
  have effect : ¬(MemoryEffect.write .q (childStack s) (base + 38#64)).touches p := by
    rintro ⟨j, room, rfl⟩
    apply c.saved_not_link inside
    rw [← child_link_base s]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)) _ room
  exact (MemoryEffect.write .q (childStack s) (base + 38#64)).frame _ _ effect

variable {profile : Profile} {base : Val} {s mid entry reversed : Cpu} {c : Invocation profile base s} {env : Environment c}
variable {firstObs rootObs secondObs revObs : List Event} {m : Mem}

theorem FirstCall.keeps_saved (first : FirstCall c env firstObs m)
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs reversed)
    (p : Val) (hit : (outerSaves s).Contains p) :
    reversed.mem.read p = (framed s).mem.read p := by
  have held : (scope profile base s).protected p := .inr (.inl (c.outer_saves_inside p hit))
  have awayTable : ¬(table s).Contains p := fun dest => c.frameTable p ⟨c.outer_saves_inside p hit, dest⟩
  have awayRoots : ¬(rootScope profile base s).exclusive p := by
    rintro (area | output)
    · rw [roots_stack_partition c.root_entry_stack] at area
      exact regionSlices_disjoint (frame s) 0 328 344 48 c.frame_valid (by decide)
        (by change 344 + 48 ≤ 392; decide) p ⟨area, hit⟩
    · exact awayTable (c.root_table ▸ output)
  have awayBits : ¬(callScope (reversalBase profile base) 6 32 entry).exclusive p := by
    rintro (dest | stack)
    · exact c.stackPoly p ⟨c.outer_saves_inside p hit,reversal_array second.ready ▸ dest⟩
    · rw [reversal_scratch_area second.ready] at stack
      exact regionSlices_disjoint (frame s) 272 56 344 48 c.frame_valid (by decide)
        (by change 344 + 48 ≤ 392; decide) p ⟨stack, hit⟩
  exact (bit.keeps p held awayBits).trans ((second.stable p held (c.saved_not_link hit)).trans
    ((root.kept p held awayRoots).trans ((first.cells p held).trans (c.entry_saved hit))))

theorem FirstCall.keep_fixed (first : FirstCall c env firstObs m)
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs reversed)
    {region : Region} (listed : region ∈ fixedRegions profile base s) (p : Val) (hit : region.Contains p) :
    reversed.mem.read p = s.mem.read p := by
  have held : (scope profile base s).protected p := .inl ⟨_, listed, hit⟩
  have noStack (stack : (frame s).Contains p) : False := c.frameFixed _ listed p ⟨stack, hit⟩
  have noTable (dest : (table s).Contains p) : False := c.tableFixed _ listed p ⟨dest, hit⟩
  have awayBits : ¬(callScope (reversalBase profile base) 6 32 entry).exclusive p := by
    intro access
    exact (c.reversal_use second.ready p access).elim noStack (fun d => d.elim noTable (fun data => c.polyFixed _ listed p ⟨data,hit⟩))
  exact (bit.keeps p held awayBits).trans ((second.stable p held (fun link => noStack (c.link_in_frame p link))).trans
    (first.root_fixed root listed p hit))

theorem FirstCall.saved_word (first : FirstCall c env firstObs m)
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs reversed)
    (i : Fin 6) :
    reversed.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  have within : savedOffset i + 8 ≤ 48 := by unfold savedOffset; have := i.isLt; omega
  have word : reversed.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (framed s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← outer_saves_base]
    exact same_cell_of_read (first.keeps_saved root second bit _
      (caller_region_contains_offset _ c.outer_saves_valid _ (by change savedOffset i + j.val < 48; have := j.isLt; omega)))
  exact word.trans (frame_saved_word .entry s i)

end Crypto.Kzg.Interpolate.X86_64
