import Proofs.KzgRootsOfUnity.Qualified.ARMCalls

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion stackRegion_slice
  stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def frameSlot (s : State) (offset bytes : Nat) : Region :=
  regionSlice (frameArea s) offset bytes

theorem Invocation.slotValid {base : Word} {s : State} {order : Nat}
    (a : Invocation base s order) {offset bytes : Nat} (fits : offset + bytes ≤ 368) :
    (frameSlot s offset bytes).Valid :=
  regionSlice_valid _ _ _ a.frameValid fits

theorem Invocation.slotInside {base : Word} {s : State} {order : Nat}
    (a : Invocation base s order) {offset bytes : Nat} (fits : offset + bytes ≤ 368)
    {p : Word} (member : (frameSlot s offset bytes).Contains p) : (frameArea s).Contains p :=
  regionSlice_inside _ _ _ a.frameValid fits p member

theorem Invocation.localAlignment {base : Word} {s : State} {order : Nat}
    (a : Invocation base s order) : (locals s).toNat % 16 = 0 :=
  stackRegion_aligned _ _ a.stackAlignment (by decide) (by have := a.stackSpace; omega)

theorem Invocation.localSpace {base : Word} {s : State} {order : Nat}
    (a : Invocation base s order) : 192 ≤ (locals s).toNat := by
  have eq := frame_base_end s.sp 176 (by have := a.stackSpace; omega)
  change (locals s).toNat + 176 = _ at eq
  have := a.stackSpace
  omega

theorem Invocation.stackReadLater {base : Word} {s t : State} {order : Nat}
    (a : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) {p : Word}
    (member : (frameArea s).Contains p) : t.mem.canRead p 1 = true :=
  readable_after path p 1 (a.stackRead p member)

theorem Invocation.stackWriteLater {base : Word} {s t : State} {order : Nat}
    (a : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) {p : Word}
    (member : (frameArea s).Contains p) : t.mem.canWrite p 1 = true :=
  (writable_after path p 1).trans (a.stackWrite p member)

theorem Invocation.sharedReadLater {base : Word} {s t : State} {order : Nat}
    (a : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) {r : Region}
    (fixed : r ∈ fixedRegions base s) {p : Word} (member : r.Contains p) :
    t.mem.canRead p 1 = true :=
  readable_after path p 1 (a.sharedRead r fixed p member)

theorem ScopedInvocation.fixedWord {base : Word} {s t : State} {order : Nat}
    (a : ScopedInvocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) {r : Region}
    (fixed : r ∈ fixedRegions base s) {offset : Nat} (fits : offset + 8 ≤ r.bytes) :
    t.mem.read64 (r.base + BitVec.ofNat 64 offset) = s.mem.read64 (r.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact a.fixedCell path fixed _ (caller_region_contains_offset r (a.validFixed r fixed) _
    (by have := i.isLt; omega))

theorem ScopedInvocation.fixedLimbs {base : Word} {s t : State} {order : Nat}
    (a : ScopedInvocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) {r : Region}
    (fixed : r ∈ fixedRegions base s) (fits : 32 ≤ r.bytes) :
    readLimbs t.mem r.base = readLimbs s.mem r.base :=
  block_read_same r (a.validFixed r fixed) fits (a.fixedCell path fixed)

theorem ScopedInvocation.preludeGrants {base : Word} {s : State} {order : Nat}
    (a : ScopedInvocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events (entered s)) : PreludeGrants base (entered s) := by
  have fixed : exponentPool base ∈ fixedRegions base s := by simp [fixedRegions]
  have sp : (entered s).sp = locals s := (entered_fields s).2.1
  refine ⟨?_, ?_, ?_, by simp [State.spAligned, sp, aligned_mask a.toInvocation.localAlignment]⟩
  · intro i
    exact caller_region_read _ _ (a.validFixed _ fixed)
      (fun _ p => a.toInvocation.sharedReadLater path fixed p) _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  · intro i
    exact (a.fixedWord path fixed (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans
      (a.exponentBytes i)
  · intro i
    have slot : frameSlot s 192 32 = ⟨locals s, 32⟩ := exponent_slot s
    have baseEq : (frameSlot s 192 32).base = (entered s).sp := by rw [slot, sp]
    rw [← baseEq]
    exact caller_region_write _ _ (a.toInvocation.slotValid (by decide : 192 + 32 ≤ 368))
      (fun _ p => a.toInvocation.stackWriteLater path (a.toInvocation.slotInside (by decide : 192 + 32 ≤ 368) p)) _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)

theorem generator_slot (s : State) : frameSlot s 256 8 = ⟨locals s + 64#64, 8⟩ := by
  rw [frameSlot, frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 112#64, 8⟩ : Region) = ⟨s.sp - 176#64 + 64#64, 8⟩
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem power_result_slot (s : State) : frameSlot s 224 32 = ⟨locals s + 32#64, 32⟩ := by
  rw [frameSlot, frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 144#64, 32⟩ : Region) = ⟨s.sp - 176#64 + 32#64, 32⟩
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem conversion_stack_slot (s : State) : frameSlot s 64 128 = stackRegion (locals s) 128 := by
  rw [frameSlot, frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 304#64, 128⟩ : Region) = ⟨s.sp - 176#64 - 128#64, 128⟩
  rw [BitVec.sub_sub]
  rfl

theorem power_stack_slot (s : State) : frameSlot s 0 192 = stackRegion (locals s) 192 := by
  rw [frameSlot, frameArea, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 368#64, 192⟩ : Region) = ⟨s.sp - 176#64 - 192#64, 192⟩
  rw [BitVec.sub_sub]
  rfl

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
