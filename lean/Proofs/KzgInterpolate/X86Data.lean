import Proofs.KzgInterpolate.X86Restoration
import Proofs.KzgInterpolate.Reference
import Proofs.KzgDomain.Qualified.ARMValue

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

namespace Crypto.Kzg.Interpolate.X86_64
open Crypto.KzgBitReversal (Index address entries reversed address_in_arena)
open Crypto.Kzg.Domain.Qualified.ARM64 (permutation_pointwise)
open Crypto.ARM64.Imported (InstructionObservation read8_of_cell projection_read64)
open Crypto.Kzg.RootsOfUnity (Prefix)
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_word)
open Crypto.X86_64 (Event MemoryEffect savedReg byteView_read64)
open Crypto.Kzg.FrInverse.X86_64 (framed)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.KzgBitReversal.X86_64 (callScope)


open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.X86_64 (byteView)

variable {profile : Profile} {base : Val} {s mid entry swapped : Cpu} {c : Invocation profile base s} {env : Environment c}
variable {firstObs rootObs secondObs revObs : List Event} {m : Mem}

theorem data_ready (first : FirstCall c env firstObs m)
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs swapped)
    : Fft.Reversed (poly s) (byteView s.mem) (byteView swapped.mem) 6 ∧
      Prefix (byteView swapped.mem) (table s).base 64 64 := by
  constructor
  case right =>
    have h := root.result.written
    rw [c.root_entry_rsi] at h
    apply prefix_cells c.tableValid h
    intro p hit
    have held : (scope profile base s).protected p := .inr (.inr (.inl hit))
    have outside : ¬(frame s).Contains p := fun f => c.frameTable p ⟨f,hit⟩
    have away : ¬(callScope (reversalBase profile base) 6 32 entry).exclusive p := by
      rintro (dest | stack)
      · exact c.tablePoly p ⟨hit,reversal_array second.ready ▸ dest⟩
      · rw [reversal_scratch_area second.ready] at stack
        exact outside (regionSlice_inside _ 272 56 c.frame_valid (by change 272+56 ≤ 392; decide) p stack)
    exact same_cell_of_read ((bit.keeps p held away).trans
      (second.stable p held (fun link => outside (c.link_in_frame p link))))
  funext i j
  let q := address (s.regs.get .rdi) (reversed 6 i) j
  have hit : (poly s).Contains q := address_in_arena (base := s.regs.get .rdi) (bits := 6) (stride := 32)
    c.polyValid (reversed 6 i) j
  have held : (scope profile base s).protected q := .inr (.inr (.inr hit))
  have outside : ¬(frame s).Contains q := fun f => c.stackPoly q ⟨f,hit⟩
  have link : ¬(childLink s).Contains q := fun a => outside (c.link_in_frame q a)
  have away : ¬(rootScope profile base s).exclusive q := by
    rintro (stack | dest)
    · exact outside (c.roots_stack_in_frame c.root_entry_stack q stack)
    · exact c.tablePoly q ⟨c.root_table ▸ dest,hit⟩
  have saved : (framed s).mem.read q = s.mem.read q := by
    change (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem.read q = _
    apply frame_saved_outside
    by_contra near
    let delta := (q - savedBase s).toNat
    have small : delta < 48 := Nat.lt_of_not_ge near
    apply outside
    apply c.outer_saves_inside
    have ins := caller_region_contains_offset _ c.outer_saves_valid delta small
    unfold delta at ins
    rw [outer_saves_base,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel] at ins
    exact ins
  have child : (rootEntry profile base s).mem.read q = s.mem.read q := by
    rw [c.root_entry_exact]
    change ((framed s).mem.writeSize .q (childStack s) (base + 38#64)).read q = _
    refine Eq.trans ((MemoryEffect.write .q (childStack s) (base + 38#64)).frame _ _ ?_) saved
    rintro ⟨k, room, he⟩
    apply link
    rw [he,← child_link_base s]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)) _ room
  have val := permutation_pointwise bit.result.values i j
  change swapped.mem.read (address (entry.regs.get .rdi) i j) =
    entry.mem.read (address (entry.regs.get .rdi) (reversed 6 i) j) at val
  rw [second.ready.dest] at val
  exact val.trans ((second.stable q held link).trans
    ((root.kept q held away).trans ((first.cells q held).trans child)))

end Crypto.Kzg.Interpolate.X86_64
