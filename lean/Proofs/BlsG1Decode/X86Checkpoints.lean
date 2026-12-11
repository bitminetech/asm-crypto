import Proofs.BlsG1Decode.X86CallerReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Uncompress.X86_64 (callerOutput callerFrame callerLink)
open Crypto.BlsG1InSubgroup.X86_64 (ownedStack outputRegion read_word_of_frame)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.FePow.X86_64 (read_outside_write)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def childLink (s : Cpu) : Region := slice (fullStack s) 2280 8

theorem childLink_base (s : Cpu) : (childLink s).base = s.regs.get .rsp - 224#64 := by
  unfold childLink fullStack slice
  dsimp only
  bv_omega

theorem childLink_frame {adx base rights s} (res : WrapperResources adx base rights s)
    (m : Mem) (v p : Val) (away : ¬(childLink s).Contains p) :
    (m.writeSize .q (s.regs.get .rsp - 224#64) v).read p = m.read p := by
  have valid : (childLink s).Valid :=
    slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  have h := caller_outside_delta (childLink s) valid p away
  rw [childLink_base] at h
  exact read_outside_write m p _ v h

theorem parser_slot {base s u} (entered : ParserEntered base s u) :
    callerOutput u = pointSlot s := by
  unfold callerOutput
  rw [entered.scratch]
  rfl

theorem parser_enter_saved {adx base rights s u} (res : WrapperResources adx base rights s)
    (entered : ParserEntered base s u) : KeptSlots s u := by
  intro p inSave
  rw [entered.memory]
  apply childLink_frame res
  intro inLink
  exact slices_disjoint _ 2280 8 2456 56 res.extent (by decide)
    (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨inLink, inSave⟩

theorem parser_leave_saved {adx base rights s u t events} (res : WrapperResources adx base rights s)
    (entered : ParserEntered base s u) (parsed : ParseReturn adx base rights u t events) :
    KeptSlots s t := by
  apply (parser_enter_saved res entered).relay
  intro p inSave
  apply parsed.frame
  · intro inside
    have tag := (stack_slices entered.stack).2.1
    exact slices_disjoint _ 912 1368 2456 56 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨tag ▸ inside, inSave⟩
  · rw [parser_slot entered, point_slice]
    intro inside
    exact slices_disjoint _ 2288 144 2456 56 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨inside, inSave⟩

theorem subgroup_enter_saved {adx base rights s prior u} (res : WrapperResources adx base rights s)
    (entered : SubgroupEntered base s prior u) (saved : KeptSlots s prior) : KeptSlots s u := by
  apply saved.relay
  intro p inSave
  rw [entered.memory]
  apply childLink_frame res
  intro inLink
  exact slices_disjoint _ 2280 8 2456 56 res.extent (by decide)
    (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨inLink, inSave⟩

theorem subgroup_leave_saved {adx base rights s prior u} (res : WrapperResources adx base rights s)
    (entered : SubgroupEntered base s prior u) (saved : KeptSlots s prior) {t : Cpu}
    (frame : ∀ p, ¬(ownedStack u).Contains p → ¬(outputRegion u).Contains p → t.mem.read p = u.mem.read p) :
    KeptSlots s t := by
  apply (subgroup_enter_saved res entered saved).relay
  intro p hit
  apply frame
  · rw [(subgroup_slots entered).2.2]
    intro inside
    exact slices_disjoint _ 0 2280 2456 56 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨inside, hit⟩
  · rw [(subgroup_slots entered).2.1]
    intro inside
    exact slices_disjoint _ 2432 8 2456 56 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨inside, hit⟩

theorem output_disjoint_slice {adx base rights s} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (offset size : Nat)
    (fits : offset + size ≤ (fullStack s).bytes) (width : 0 < size)
    (p : Val) (out : (callerOutput s).Contains p) : ¬(slice (fullStack s) offset size).Contains p :=
  fun held => output.apart p ⟨slice_inside _ _ _ res.extent fits width p held, out⟩

theorem parser_leave_output {adx base rights s u t events} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s)
    (entered : ParserEntered base s u) (parsed : ParseReturn adx base rights u t events)
    (p : Val) (out : (callerOutput s).Contains p) : t.mem.read p = s.mem.read p := by
  have safe := output_disjoint_slice res output
  rw [parsed.frame p
    (by rw [(stack_slices entered.stack).2.1]; exact safe 912 1368 (by change _ ≤ 2512; decide) (by decide) p out)
    (by rw [parser_slot entered, point_slice]; exact safe 2288 144 (by change _ ≤ 2512; decide) (by decide) p out),
    entered.memory, childLink_frame res _ _ _ (safe 2280 8 (by change _ ≤ 2512; decide) (by decide) p out)]
  let area : Region := slice (fullStack s) 2456 48
  have areaBase : area.base = s.regs.get .rsp - 48#64 := return_slot_base s
  have valid := slice_valid _ 2456 48 res.extent (by change _ ≤ 2512; decide) (by decide)
  have away := safe 2456 48 (by change _ ≤ 2512; decide) (by decide) p out
  have delta := caller_outside_delta area valid p away
  rw [areaBase] at delta
  have before := Crypto.HMACSHA256.X86_64.frame_saved_outside .key s p delta
  rwa [Crypto.HMACSHA256.X86_64.frame_saved_memory] at before

theorem subgroup_leave_output {adx base rights s prior u} {t : Cpu} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (entered : SubgroupEntered base s prior u)
    (frame : ∀ p, ¬(ownedStack u).Contains p → ¬(outputRegion u).Contains p → t.mem.read p = u.mem.read p)
    (p : Val) (out : (callerOutput s).Contains p) : t.mem.read p = prior.mem.read p := by
  have safe := output_disjoint_slice res output
  rw [frame p
    (by rw [(subgroup_slots entered).2.2]; exact safe 0 2280 (by change _ ≤ 2512; decide) (by decide) p out)
    (by rw [(subgroup_slots entered).2.1]; exact safe 2432 8 (by change _ ≤ 2512; decide) (by decide) p out),
    entered.memory, childLink_frame res _ _ _ (safe 2280 8 (by change _ ≤ 2512; decide) (by decide) p out)]

end Crypto.BlsG1Decode.X86_64
