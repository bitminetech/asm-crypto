import Proofs.KzgInterpolate.X86Suffix
import Proofs.KzgInterpolate.X86PrefixPair
import Proofs.KzgInterpolate.Finish
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (tableArea)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (Event DataByte MemoryEffect ReportedAccess byteView_read64)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)



set_option maxHeartbeats 800000
structure Transition {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (mid : Cpu) (trace : List Event) (out : Cpu) : Prop where
  ran : LinkedSchedule (family profile base) c.authority env tick mid trace out
  accesses : ∀ e ∈ trace, CallAccess (scope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)
  stable : ∀ p, (scope profile base s).protected p → ¬(childLink s).Contains p → out.mem.read p = mid.mem.read p

variable {profile : Profile} {base : Val} {s reversed : Cpu} (c : Invocation profile base s)
    (env : Environment c) (tick : Nat)
    (fixed : ∀ p, staticRegion profile base s p → reversed.mem.read p = s.mem.read p)
    (stackIn : reversed.regs.get .rsp = s.regs.get .rsp - 56#64) (live : reversed.ms = none)
include fixed stackIn live
theorem Invocation.invert_replay (target : canonical (invertBase profile base) = true)
    (pc : reversed.rip = base + 85#64) :
    LinkedReplay (family profile base) c.authority reversed
      (observations (prepareInvert ++ [invertCall profile]) reversed) (invertEntry profile base reversed) := by
  have code : Crypto.X86_64.FieldReplay.loaded profile.bytes base reversed := by
    intro j within
    let region := codeRegion profile base
    have listed : region ∈ fixedRegions profile base s := List.mem_cons_of_mem _ List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) j within
    exact (congrArg UInt8.ofBitVec (fixed _ ⟨region,List.mem_cons_of_mem _ List.mem_cons_self,hit⟩)).trans (c.parentCode j within)
  have effect : execute (prepareInvert ++ [invertCall profile]) reversed = invertEntry profile base reversed := by
    rw [execute_append, prepare_invert_effect profile base reversed pc live]
    rfl
  have active : (invertEntry profile base reversed).ms = none := by
    rw [first_invert c target pc live]
    simp only [invertReady,live]
  rw [← effect]
  exact fragment_replay (invert_checked profile) pc code c.wrapper_code
    (fun _ e _ a => c.invert_grants pc stackIn live e a) ((congrArg Cpu.ms effect).trans active)

theorem Invocation.invert_transition (target : canonical (invertBase profile base) = true)
    (pcIn : reversed.rip = base + 85#64) :
    ∃ out, Transition c env tick reversed (invertTrace profile base (s.regs.get .rsp - 56#64)) out ∧
      out.rip = invertBase profile base ∧ out.regs.get .rsp = childStack s ∧ out.ms = none ∧
      out.mem.readSize .q (out.regs.get .rsp) = base + 100#64 ∧
      out.regs.get .rdi = reversed.regs.get .r12 ∧ out.regs.get .rsi = reversed.regs.get .rbp + 2048#64 ∧
      out.regs.get .rbx = reversed.regs.get .rbx ∧ out.regs.get .rbp = reversed.regs.get .rbp := by
  have replay := c.invert_replay fixed stackIn live target pcIn
  have effect := first_invert c target pcIn live
  have stored : reversed.regs.get .rsp - 8#64 = childStack s := by
    rw [stackIn, childStack, BitVec.sub_sub]
    rfl
  obtain ⟨memory, run, held⟩ := replay.scheduled env c.permissions c.wrapper_held tick
    reversed.mem (KeepsBorrowed.refl _ _)
  let actual : Cpu := {invertEntry profile base reversed with mem := memory}
  have initial : ({reversed with mem := reversed.mem} : Cpu) = reversed := by cases reversed; rfl
  have scheduled : LinkedSchedule (family profile base) c.authority env tick reversed
      (observations (prepareInvert ++ [invertCall profile]) reversed) actual :=
    Eq.mp (congrArg (fun u : Cpu => LinkedSchedule (family profile base) c.authority env tick u
      (observations (prepareInvert ++ [invertCall profile]) reversed) actual) initial) run
  have pc : actual.rip = invertBase profile base := by change (invertEntry profile base reversed).rip = _; rw [effect]
  have stack : actual.regs.get .rsp = childStack s := by
    change (invertEntry profile base reversed).regs.get .rsp = _
    rw [effect]
    change ((invertReady profile base reversed).regs.set .rsp (reversed.regs.get .rsp - 8#64)).get .rsp = _
    exact (Regs.get_set_same _ _ _).trans stored
  have alive : actual.ms = none := by
    change (invertEntry profile base reversed).ms = _
    rw [effect]
    simp only [invertReady,live]
  have linkValid : (childLink s).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)
  have link : actual.mem.readSize .q (actual.regs.get .rsp) = base + 100#64 := by
    have same : memory.readSize .q (childStack s) = (invertEntry profile base reversed).mem.readSize .q (childStack s) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      apply same_cell_of_read
      apply held
      have inside : (childLink s).Contains (childStack s + BitVec.ofNat 64 j.val) := by
        rw [← child_link_base s]
        exact caller_region_contains_offset _ linkValid j.val j.isLt
      exact .inr (.inl (c.link_in_frame _ inside))
    have serial : (invertEntry profile base reversed).mem.readSize .q (childStack s) = base + 100#64 := by
      rw [effect, stored,invertReady]
      change (reversed.mem.writeSize .q (childStack s) (base + 100#64)).readSize .q (childStack s) = _
      exact X86.readSize_writeSize_q _ _ _
    rw [stack]
    exact same.trans serial
  have obs := invert_trace (profile := profile) pcIn live
  rw [stackIn] at obs
  refine ⟨actual,⟨?_,?_,?_⟩,pc,stack,alive,link,?_,?_,?_,?_⟩
  · rw [← obs]
    exact scheduled
  · rw [← obs]
    exact replay.borrowed_accesses c.permissions
  · intro p owned outside
    have notWritten : ¬(MemoryEffect.write .q (childStack s) (base + 100#64)).touches p := by
      rintro ⟨j, fit, rfl⟩
      apply outside
      rw [← child_link_base s]
      exact caller_region_contains_offset _ linkValid _ fit
    exact (held p owned).trans (by
      rw [effect, stored,invertReady]
      change ((MemoryEffect.write .q (childStack s) (base + 100#64)).apply reversed.mem).read p = _
      exact (MemoryEffect.write .q (childStack s) (base + 100#64)).frame _ _ notWritten)
  · change (invertEntry profile base reversed).regs.get .rdi = _
    rw [effect]
    simp (config := {decide := true}) only [invertReady,Regs.get_set_same,Regs.get_set_ne]
  · change (invertEntry profile base reversed).regs.get .rsi = _
    rw [effect]
    simp (config := {decide := true}) only [invertReady,Regs.get_set_same,Regs.get_set_ne]
  · change (invertEntry profile base reversed).regs.get .rbx = _
    rw [effect]
    simp (config := {decide := true}) only [invertReady,Regs.get_set_same,Regs.get_set_ne]
  · change (invertEntry profile base reversed).regs.get .rbp = _
    rw [effect]
    simp (config := {decide := true}) only [invertReady,Regs.get_set_same,Regs.get_set_ne]

theorem Invocation.shift_replay (target : canonical (shiftBase profile base) = true)
    (pc : reversed.rip = base + 100#64) :
    LinkedReplay (family profile base) c.authority reversed
      (observations (prepareShift profile ++ [shiftCall profile]) reversed) (shiftEntry profile base reversed) := by
  have code : Crypto.X86_64.FieldReplay.loaded profile.bytes base reversed := by
    intro j within
    let region := codeRegion profile base
    have listed : region ∈ fixedRegions profile base s := List.mem_cons_of_mem _ List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) j within
    exact (congrArg UInt8.ofBitVec (fixed _ ⟨region,List.mem_cons_of_mem _ List.mem_cons_self,hit⟩)).trans (c.parentCode j within)
  have effect : execute (prepareShift profile ++ [shiftCall profile]) reversed = shiftEntry profile base reversed := by
    rw [execute_append, prepare_shift_effect profile base reversed pc live]
    rfl
  have active : (shiftEntry profile base reversed).ms = none := by
    rw [first_shift c target pc live]
    simp only [shiftReady,live]
  rw [← effect]
  exact fragment_replay (shift_checked profile) pc code c.wrapper_code
    (fun _ e _ a => c.shift_grants pc stackIn live e a) ((congrArg Cpu.ms effect).trans active)

theorem Invocation.shift_transition (target : canonical (shiftBase profile base) = true)
    (pcIn : reversed.rip = base + 100#64) :
    ∃ out, Transition c env tick reversed (shiftTrace profile base (s.regs.get .rsp - 56#64)) out ∧
      out.rip = shiftBase profile base ∧ out.regs.get .rsp = childStack s ∧ out.ms = none ∧
      out.mem.readSize .q (out.regs.get .rsp) = base + 122#64 ∧
      out.regs.get .rdi = reversed.regs.get .rbx ∧ out.regs.get .rsi = inputAddress base profile.reversalOrderDelta ∧
      out.regs.get .rdx = reversed.regs.get .rbp + 2048#64 := by
  have replay := c.shift_replay fixed stackIn live target pcIn
  have effect := first_shift c target pcIn live
  have stored : reversed.regs.get .rsp - 8#64 = childStack s := by
    rw [stackIn, childStack, BitVec.sub_sub]
    rfl
  obtain ⟨memory, run, held⟩ := replay.scheduled env c.permissions c.wrapper_held tick
    reversed.mem (KeepsBorrowed.refl _ _)
  let actual : Cpu := {shiftEntry profile base reversed with mem := memory}
  have initial : ({reversed with mem := reversed.mem} : Cpu) = reversed := by cases reversed; rfl
  have scheduled : LinkedSchedule (family profile base) c.authority env tick reversed
      (observations (prepareShift profile ++ [shiftCall profile]) reversed) actual :=
    Eq.mp (congrArg (fun u : Cpu => LinkedSchedule (family profile base) c.authority env tick u
      (observations (prepareShift profile ++ [shiftCall profile]) reversed) actual) initial) run
  have pc : actual.rip = shiftBase profile base := by change (shiftEntry profile base reversed).rip = _; rw [effect]
  have stack : actual.regs.get .rsp = childStack s := by
    change (shiftEntry profile base reversed).regs.get .rsp = _
    rw [effect]
    change ((shiftReady profile base reversed).regs.set .rsp (reversed.regs.get .rsp - 8#64)).get .rsp = _
    exact (Regs.get_set_same _ _ _).trans stored
  have alive : actual.ms = none := by
    change (shiftEntry profile base reversed).ms = _
    rw [effect]
    simp only [shiftReady,live]
  have linkValid : (childLink s).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)
  have link : actual.mem.readSize .q (actual.regs.get .rsp) = base + 122#64 := by
    have same : memory.readSize .q (childStack s) = (shiftEntry profile base reversed).mem.readSize .q (childStack s) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      apply same_cell_of_read
      apply held
      have inside : (childLink s).Contains (childStack s + BitVec.ofNat 64 j.val) := by
        rw [← child_link_base s]
        exact caller_region_contains_offset _ linkValid j.val j.isLt
      exact .inr (.inl (c.link_in_frame _ inside))
    have serial : (shiftEntry profile base reversed).mem.readSize .q (childStack s) = base + 122#64 := by
      rw [effect, stored,shiftReady]
      change (reversed.mem.writeSize .q (childStack s) (base + 122#64)).readSize .q (childStack s) = _
      exact X86.readSize_writeSize_q _ _ _
    rw [stack]
    exact same.trans serial
  have obs := shift_trace (profile := profile) pcIn live
  rw [stackIn] at obs
  refine ⟨actual,⟨?_,?_,?_⟩,pc,stack,alive,link,?_,?_,?_⟩
  · rw [← obs]
    exact scheduled
  · rw [← obs]
    exact replay.borrowed_accesses c.permissions
  · intro p owned outside
    have notWritten : ¬(MemoryEffect.write .q (childStack s) (base + 122#64)).touches p := by
      rintro ⟨j, fit, rfl⟩
      apply outside
      rw [← child_link_base s]
      exact caller_region_contains_offset _ linkValid _ fit
    exact (held p owned).trans (by
      rw [effect, stored,shiftReady]
      change ((MemoryEffect.write .q (childStack s) (base + 122#64)).apply reversed.mem).read p = _
      exact (MemoryEffect.write .q (childStack s) (base + 122#64)).frame _ _ notWritten)
  · change (shiftEntry profile base reversed).regs.get .rdi = _
    rw [effect]
    simp (config := {decide := true}) only [shiftReady,Regs.get_set_same,Regs.get_set_ne]
  · change (shiftEntry profile base reversed).regs.get .rsi = _
    rw [effect]
    simp (config := {decide := true}) only [shiftReady,Regs.get_set_same,Regs.get_set_ne]
  · change (shiftEntry profile base reversed).regs.get .rdx = _
    rw [effect]
    simp (config := {decide := true}) only [shiftReady,Regs.get_set_same,Regs.get_set_ne]

end Crypto.Kzg.Interpolate.X86_64
