import Proofs.BlsG2Decode.X86CallerReturn
import Proofs.Ed25519FePow.X86FreshValues

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.FePow.X86_64 (read_outside_write)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def callerFrame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1728#64, 1728⟩
def ownedStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 3608#64, 3608⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 8⟩

structure ParserFrame (s t : Cpu) : Prop where
  frame : ∀ p, ¬ (callerFrame s).Contains p → ¬ (callerOutput s).Contains p → t.mem.read p = s.mem.read p

theorem parser_slice {s u : Cpu} (stack : u.regs.get .rsp = s.regs.get .rsp - 368#64) :
    callerFrame u = slice (fullStack s) 1880 1728 := by
  unfold callerFrame slice fullStack
  rw [stack]
  congr 1
  bv_omega

theorem subgroup_slots {base s prior u} (entry : SubgroupEntered base s prior u) :
    outputRegion u = slice (fullStack s) 3904 8 ∧ ownedStack u = slice (fullStack s) 0 3608 := by
  constructor
  · unfold outputRegion
    rw [entry.flag, flag_slice]
    rfl
  · unfold ownedStack slice fullStack
    rw [entry.stack]
    congr 1
    bv_omega

def childLink (s : Cpu) : Region := slice (fullStack s) 3608 8

theorem childLink_base (s : Cpu) : (childLink s).base = s.regs.get .rsp - 368#64 := by
  unfold childLink fullStack slice
  dsimp only
  bv_omega

theorem childLink_frame {adx base rights s} (res : WrapperResources adx base rights s)
    (m : Mem) (v p : Val) (away : ¬(childLink s).Contains p) :
    (m.writeSize .q (s.regs.get .rsp - 368#64) v).read p = m.read p := by
  have valid : (childLink s).Valid :=
    slice_valid _ _ _ res.extent (by change _ ≤ 3984; decide) (by decide)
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
  exact slices_disjoint _ 3608 8 3928 56 res.extent (by decide)
    (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨inLink, inSave⟩

theorem parser_leave_saved {adx base rights s u t} (res : WrapperResources adx base rights s)
    (entered : ParserEntered base s u) (parsed : ParserFrame u t) :
    KeptSlots s t := by
  apply (parser_enter_saved res entered).relay
  intro p inSave
  apply parsed.frame
  · intro inside
    have tag := parser_slice entered.stack
    exact slices_disjoint _ 1880 1728 3928 56 res.extent (by decide)
      (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨tag ▸ inside, inSave⟩
  · rw [parser_slot entered, point_slice]
    intro inside
    exact slices_disjoint _ 3616 288 3928 56 res.extent (by decide)
      (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨inside, inSave⟩

theorem subgroup_enter_saved {adx base rights s prior u} (res : WrapperResources adx base rights s)
    (entered : SubgroupEntered base s prior u) (saved : KeptSlots s prior) : KeptSlots s u := by
  apply saved.relay
  intro p inSave
  rw [entered.memory]
  apply childLink_frame res
  intro inLink
  exact slices_disjoint _ 3608 8 3928 56 res.extent (by decide)
    (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨inLink, inSave⟩

theorem subgroup_leave_saved {adx base rights s prior u} (res : WrapperResources adx base rights s)
    (entered : SubgroupEntered base s prior u) (saved : KeptSlots s prior) {t : Cpu}
    (frame : ∀ p, ¬(ownedStack u).Contains p → ¬(outputRegion u).Contains p → t.mem.read p = u.mem.read p) :
    KeptSlots s t := by
  apply (subgroup_enter_saved res entered saved).relay
  intro p hit
  apply frame
  · rw [(subgroup_slots entered).2]
    intro inside
    exact slices_disjoint _ 0 3608 3928 56 res.extent (by decide)
      (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨inside, hit⟩
  · rw [(subgroup_slots entered).1]
    intro inside
    exact slices_disjoint _ 3904 8 3928 56 res.extent (by decide)
      (by change _ ≤ 3984; decide) (by decide) (by decide) p ⟨inside, hit⟩

theorem output_disjoint_slice {adx base rights s} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s) (offset size : Nat)
    (fits : offset + size ≤ (fullStack s).bytes) (width : 0 < size)
    (p : Val) (out : (callerOutput s).Contains p) : ¬(slice (fullStack s) offset size).Contains p :=
  fun held => output.apart p ⟨slice_inside _ _ _ res.extent fits width p held, out⟩

theorem parser_leave_output {adx base rights s u t} (res : WrapperResources adx base rights s)
    (output : OutputStatic rights s)
    (entered : ParserEntered base s u) (parsed : ParserFrame u t)
    (p : Val) (out : (callerOutput s).Contains p) : t.mem.read p = s.mem.read p := by
  have safe := output_disjoint_slice res output
  rw [parsed.frame p
    (by rw [parser_slice entered.stack]; exact safe 1880 1728 (by change _ ≤ 3984; decide) (by decide) p out)
    (by rw [parser_slot entered, point_slice]; exact safe 3616 288 (by change _ ≤ 3984; decide) (by decide) p out),
    entered.memory, childLink_frame res _ _ _ (safe 3608 8 (by change _ ≤ 3984; decide) (by decide) p out)]
  let area : Region := slice (fullStack s) 3928 48
  have areaBase : area.base = s.regs.get .rsp - 48#64 := return_slot_base s
  have valid := slice_valid _ 3928 48 res.extent (by change _ ≤ 3984; decide) (by decide)
  have away := safe 3928 48 (by change _ ≤ 3984; decide) (by decide) p out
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
    (by rw [(subgroup_slots entered).2]; exact safe 0 3608 (by change _ ≤ 3984; decide) (by decide) p out)
    (by rw [(subgroup_slots entered).1]; exact safe 3904 8 (by change _ ≤ 3984; decide) (by decide) p out),
    entered.memory, childLink_frame res _ _ _ (safe 3608 8 (by change _ ≤ 3984; decide) (by decide) p out)]

#print axioms parser_slice
#print axioms subgroup_slots
#print axioms childLink_base
#print axioms childLink_frame
#print axioms parser_slot
#print axioms parser_enter_saved
#print axioms parser_leave_saved
#print axioms subgroup_enter_saved
#print axioms subgroup_leave_saved
#print axioms output_disjoint_slice
#print axioms parser_leave_output
#print axioms subgroup_leave_output

end Crypto.BlsG2Decode.X86_64
