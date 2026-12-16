import Proofs.KzgInterpolate.X86ReversalInvoke

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte MemoryEffect ReportedAccess byteView_read64)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)

structure SecondCall {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (trace : List Event) (out : Cpu) : Prop where
  ran : LinkedSchedule (family profile base) c.authority env tick mid trace out
  ready : ReversalReady profile base s out
  accesses : ∀ e ∈ trace, CallAccess (scope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)
  stable : ∀ p, (scope profile base s).protected p → ¬(childLink s).Contains p → out.mem.read p = mid.mem.read p
  shiftPtr : out.regs.get .r12 = mid.regs.get .r12
  buffers : out.regs.get .rbx = mid.regs.get .rbx ∧ out.regs.get .rbp = mid.regs.get .rbp
  observe : trace = reversalTrace profile base (mid.regs.get .rsp)

set_option maxHeartbeats 4500000 in
theorem FirstCall.run_second {profile : Profile} {base : Val} {s mid : Cpu} {c : Invocation profile base s} {env : Environment c}
    {before rootObs : List Event} {m : Mem} (first : FirstCall c env before m)
    (root : RootsRun c env before.length m rootObs mid) :
    ∃ obs out, SecondCall (mid := mid) c env (before.length + rootObs.length) obs out := by
  have arguments := root.middle_arguments
  have effect := first_reversal c arguments.1 arguments.2.2.2
  have stored : mid.regs.get .rsp - 8#64 = childStack s := by
    rw [arguments.2.1, childStack, BitVec.sub_sub]
    rfl
  have replay := first.second root
  have codeFixed := c.fixedValid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    : Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ∈ fixedRegions profile base s)
  have codeLength := Crypto.KzgBitReversal.X86_64.image_length
  have atCode (j : Nat) (inside : j < Crypto.Keccak256.byteLength Crypto.KzgBitReversal.x86Instructions) :
      (Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base)).Contains
        (reversalBase profile base + BitVec.ofNat 64 j) := by
    apply caller_region_contains_offset _ codeFixed
    rw [codeLength] at inside
    exact inside
  have preserveCode : loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) mid := by
    intro j fit
    have same := first.root_fixed root (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ (atCode j fit)
    exact (congrArg UInt8.ofBitVec same).trans (c.reversalCode j fit)
  have serialCode := replay.keeps_code ⟨c.reversalExecute.code, c.reversalExecute.separate⟩ preserveCode
  obtain ⟨memory, run, held⟩ := replay.scheduled env c.permissions c.wrapper_held (before.length + rootObs.length)
    mid.mem (KeepsBorrowed.refl _ _)
  let actual : Cpu := {reversalEntry profile base mid with mem := memory}
  have initial : ({mid with mem := mid.mem} : Cpu) = mid := by cases mid; rfl
  have scheduled : LinkedSchedule (family profile base) c.authority env (before.length + rootObs.length) mid
      (observations (prepareReversal profile ++ [reversalCall profile]) mid) actual :=
    Eq.mp (congrArg (fun u : Cpu => LinkedSchedule (family profile base) c.authority env (before.length + rootObs.length) u
      (observations (prepareReversal profile ++ [reversalCall profile]) mid) actual) initial) run
  have pc : actual.rip = reversalBase profile base := by change (reversalEntry profile base mid).rip = _; rw [effect]
  have stack : actual.regs.get .rsp = childStack s := by
    change (reversalEntry profile base mid).regs.get .rsp = _
    rw [effect]
    change ((reversalReady profile base mid).regs.set .rsp (mid.regs.get .rsp - 8#64)).get .rsp = _
    exact (Regs.get_set_same _ _ _).trans stored
  have dest : actual.regs.get .rdi = s.regs.get .rdi := by
    change (reversalEntry profile base mid).regs.get .rdi = _
    rw [effect]
    change ((((mid.regs.set .rdi (mid.regs.get .rbx)).set .rsi (inputAddress base profile.reversalOrderDelta)).set .rdx (inputAddress base profile.reversalStrideDelta)).set .rsp
      (mid.regs.get .rsp - 8#64)).get .rdi = _
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, arguments.2.2.1]
  have length : actual.regs.get .rsi = (orderRegion profile base).base := by
    change (reversalEntry profile base mid).regs.get .rsi = _
    rw [effect]
    change ((((mid.regs.set .rdi (mid.regs.get .rbx)).set .rsi (inputAddress base profile.reversalOrderDelta)).set .rdx (inputAddress base profile.reversalStrideDelta)).set .rsp
      (mid.regs.get .rsp - 8#64)).get .rsi = _
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, orderRegion]
  have stride : actual.regs.get .rdx = (strideRegion profile base).base := by
    change (reversalEntry profile base mid).regs.get .rdx = _
    rw [effect]
    change ((((mid.regs.set .rdi (mid.regs.get .rbx)).set .rsi (inputAddress base profile.reversalOrderDelta)).set .rdx (inputAddress base profile.reversalStrideDelta)).set .rsp
      (mid.regs.get .rsp - 8#64)).get .rdx = _
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, strideRegion]
  have live : actual.ms = none := by
    change (reversalEntry profile base mid).ms = _
    rw [effect]
    exact arguments.2.2.2
  have linkValid : (childLink s).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)
  have link : actual.mem.readSize .q (actual.regs.get .rsp) = base + 60#64 := by
    have same : memory.readSize .q (childStack s) = (reversalEntry profile base mid).mem.readSize .q (childStack s) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      apply same_cell_of_read
      apply held
      have inside : (childLink s).Contains (childStack s + BitVec.ofNat 64 j.val) := by
        rw [← child_link_base s]
        exact caller_region_contains_offset _ linkValid j.val j.isLt
      exact .inr (.inl (c.link_in_frame _ inside))
    have serial : (reversalEntry profile base mid).mem.readSize .q (childStack s) = base + 60#64 := by
      rw [effect, stored]
      change (mid.mem.writeSize .q (childStack s) (base + 60#64)).readSize .q (childStack s) = _
      exact X86.readSize_writeSize_q _ _ _
    rw [stack]
    exact same.trans serial
  have loadedActual : Crypto.Poly1305.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) actual := by
    intro j inside
    have same := held _ (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), atCode j inside⟩)
    exact (congrArg UInt8.ofBitVec same).trans (serialCode j inside)
  have const (r : Region) (listed : r ∈ fixedRegions profile base s) (bytes : r.bytes = 8) :
      actual.mem.readSize .q r.base = s.mem.readSize .q r.base := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have fit : j.val < r.bytes := by rw [bytes]; exact j.isLt
    have inside := caller_region_contains_offset _ (c.fixedValid _ listed) j.val fit
    have notWritable : ¬c.authority.writable (r.base + BitVec.ofNat 64 j.val) := by
      intro writes
      rcases c.permissions.write _ writes with f | t | d
      · exact c.frameFixed r listed _ ⟨f, inside⟩
      · exact c.tableFixed r listed _ ⟨t, inside⟩
      · exact c.polyFixed r listed _ ⟨d, inside⟩
    exact same_cell_of_read ((held _ (.inl ⟨_, listed, inside⟩)).trans
      ((replay.keeps_unwritable _ notWritable).trans (first.root_fixed root listed _ inside)))
  have order : actual.mem.readSize .q (actual.regs.get .rsi) = 64#64 := by
    rw [length]
    exact (const _ (by simp [fixedRegions]) rfl).trans c.reverseOrder
  have width : actual.mem.readSize .q (actual.regs.get .rdx) = 32#64 := by
    rw [stride]
    exact (const _ (by simp [fixedRegions]) rfl).trans c.reverseStride
  have shiftPtr : actual.regs.get .r12 = mid.regs.get .r12 := by
    change (reversalEntry profile base mid).regs.get .r12 = _
    rw [effect]
    simp (config := {decide := true}) only [reversalReady, Regs.get_set_ne]
  have buffers : actual.regs.get .rbx = mid.regs.get .rbx ∧ actual.regs.get .rbp = mid.regs.get .rbp := by
    change (reversalEntry profile base mid).regs.get .rbx = _ ∧ (reversalEntry profile base mid).regs.get .rbp = _
    rw [effect]
    simp (config := {decide := true}) only [reversalReady, Regs.get_set_ne]
  refine ⟨_, actual, scheduled, ⟨pc, live, stack, dest, length, order, stride, width, link, loadedActual⟩,
    replay.borrowed_accesses c.permissions, ?_, shiftPtr, buffers, reversal_trace arguments.1 arguments.2.2.2⟩
  intro p owned outside
  have notWritten : ¬(MemoryEffect.write .q (childStack s) (base + 60#64)).touches p := by
    rintro ⟨j, fit, rfl⟩
    apply outside
    rw [← child_link_base s]
    exact caller_region_contains_offset _ linkValid _ fit
  exact (held p owned).trans (by
    rw [effect, stored]
    change ((MemoryEffect.write .q (childStack s) (base + 60#64)).apply mid.mem).read p = _
    exact (MemoryEffect.write .q (childStack s) (base + 60#64)).frame _ _ notWritten)

end Crypto.Kzg.Interpolate.X86_64
