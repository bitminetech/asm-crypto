import Proofs.Ed25519PointDecode.RISCV64Geometry
import Proofs.Poly1305.RISCV64MacFinish
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access InRegion)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (dataEvents dataEvents_append execute Op scalar callerEnter callerLeave
  caller_enter_data reservedStack savedOffset caller_return_events)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside alignedOffset)
open Crypto.Ed25519.PointEncode.RISCV64 (areaAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_read_of_bytes caller_write_of_bytes)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots allPerm_eq_of_perm)

theorem readInputData (s : CPU) : dataEvents readInput s =
    [0, 8, 16, 24].map (fun i : Nat => Access.read (s.reg 10#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, readInput, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all

theorem writeOrdinateData (s : CPU) : dataEvents writeOrdinate s =
    [0, 8, 16, 24].map (fun i : Nat => Access.write (s.reg 2#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, writeOrdinate, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all

theorem initConstantsData (s : CPU) : dataEvents initConstants s =
    [288, 296, 304, 312, 320, 328, 336, 344].map (fun i : Nat => Access.write (s.reg 2#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, initConstants, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all

theorem firstCheckData (s : CPU) : dataEvents firstCheck s =
    [224, 128, 232, 136, 240, 144, 248, 152].map (fun i : Nat => Access.read (s.reg 2#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, firstCheck, compareWords, moreXor, loadLimb, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all

theorem secondCheckData (s : CPU) : dataEvents secondCheck s =
    [224, 192, 232, 200, 240, 208, 248, 216].map (fun i : Nat => Access.read (s.reg 2#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, secondCheck, compareWords, moreXor, loadLimb, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all

theorem nonzeroCheckData (s : CPU) : dataEvents checkNonzero s =
    [96, 104, 112, 120].map (fun i : Nat => Access.read (s.reg 2#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, checkNonzero, nonzeroWords, loadLimb, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all

theorem parityCheckData (s : CPU) : dataEvents checkParity s =
    [96].map (fun i : Nat => Access.read (s.reg 2#5 + BitVec.ofNat 64 i) .double) := by
  simp (config := {decide := true}) [dataEvents, checkParity, loadLimb, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  all_goals split <;> simp_all



set_option maxRecDepth 16000 in
theorem outputCoordinatesData (s : CPU) : dataEvents outputCoordinates s =
    [Access.read (s.reg 2#5 + 96#64) .double,
     Access.write (s.reg 8#5 + 0#64) .double,
     Access.read (s.reg 2#5 + 104#64) .double,
     Access.write (s.reg 8#5 + 8#64) .double,
     Access.read (s.reg 2#5 + 112#64) .double,
     Access.write (s.reg 8#5 + 16#64) .double,
     Access.read (s.reg 2#5 + 120#64) .double,
     Access.write (s.reg 8#5 + 24#64) .double,
     Access.read (s.reg 2#5 + 0#64) .double,
     Access.write (s.reg 8#5 + 32#64) .double,
     Access.read (s.reg 2#5 + 8#64) .double,
     Access.write (s.reg 8#5 + 40#64) .double,
     Access.read (s.reg 2#5 + 16#64) .double,
     Access.write (s.reg 8#5 + 48#64) .double,
     Access.read (s.reg 2#5 + 24#64) .double,
     Access.write (s.reg 8#5 + 56#64) .double,
     Access.write (s.reg 8#5 + 64#64) .double,
     Access.write (s.reg 8#5 + 72#64) .double,
     Access.write (s.reg 8#5 + 80#64) .double,
     Access.write (s.reg 8#5 + 88#64) .double] := by
  simp (config := {decide := true}) [dataEvents, outputCoordinates, outputWord, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, CPU.write,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]


theorem readGrant (s : CPU) (r : Region) (ram : RAMWindow r.base r.bytes)
    (aligned : r.base.toNat % 8 = 0) (bytes : ∀ p, r.Contains p → s.mem.canRead p 1 = true)
    (off : Nat) (fit : off + 8 ≤ r.bytes) (alignedOff : off % 8 = 0) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true ∧
      RAMWindow (r.base + BitVec.ofNat 64 off) 8 := by
  have bounded : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double :=
    ⟨off, fit, alignedOff, rfl⟩
  exact ⟨bounded.permitted_read aligned (caller_read_of_bytes _ _ _ (fun i hi => bytes _
    (caller_region_contains_offset r ram.noWrap i hi))), ram.offset fit (by decide)⟩

theorem writeGrant (s : CPU) (r : Region) (ram : RAMWindow r.base r.bytes)
    (aligned : r.base.toNat % 8 = 0) (bytes : ∀ p, r.Contains p → s.mem.canWrite p 1 = true)
    (off : Nat) (fit : off + 8 ≤ r.bytes) (alignedOff : off % 8 = 0) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true ∧
      RAMWindow (r.base + BitVec.ofNat 64 off) 8 := by
  have bounded : InRegion r.base r.bytes (r.base + BitVec.ofNat 64 off) .double :=
    ⟨off, fit, alignedOff, rfl⟩
  exact ⟨bounded.permitted_write aligned (caller_write_of_bytes _ _ _ (fun i hi => bytes _
    (caller_region_contains_offset r ram.noWrap i hi))), ram.offset fit (by decide)⟩

theorem DecoderGeometry.frameRAM {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) : RAMWindow (frameArea s).base 464 := by
  rw [stackBaseOffset]
  exact c.stack.ram.offset (by decide : 272 + 464 ≤ 736) (by decide)

theorem DecoderGeometry.frameAlignment {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) : (frameArea s).base.toNat % 8 = 0 := by
  rw [stackBaseOffset]
  exact alignedOffset _ 272#64 c.stack.aligned (by decide)

theorem DecoderGeometry.frameAccess {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (perm : ∀ p, state.mem.perm p = s.mem.perm p)
    (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (p : Addr) (inside : (frameArea s).Contains p) :
    state.mem.canRead p 1 = true ∧ state.mem.canWrite p 1 = true := by
  have protectedByte : (storageArea s).Contains p := by
    rw [frameInStorage] at inside
    exact slice_inside c.stack.ram.noWrap (by change 272 + 464 ≤ 736; decide) (by decide) p inside
  have ⟨r, w⟩ := areaAccess c.stack p protectedByte
  exact ⟨read p r, (allPerm_eq_of_perm perm _ p 1).trans w⟩

private theorem slotIndex (s : FrameSlot) (h : s ∈ frameSlots) : s.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun x => decide (x.index < 13)) = true by decide +kernel) s h)

set_option maxRecDepth 16000 in
theorem DecoderGeometry.entryData {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) (a : Access)
    (member : a ∈ dataEvents (callerEnter 352 ++ readInput ++ writeOrdinate) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [List.append_assoc, dataEvents_append, dataEvents_append, caller_enter_data] at member
  have write (off : Nat) (h : off + 8 ≤ 464) (align : off % 8 = 0) :=
    writeGrant s (frameArea s) c.frameRAM c.frameAlignment (fun p hit => (c.frameAccess (fun _ => rfl) (fun _ h => h) p hit).2)
      off h align
  have sp : (savedFrame s).reg 2#5 = (frameArea s).base := by
    simp (config := {decide := true}) [savedFrame, frameArea, CPU.reg, CPU.put, reservedStack,
      (Crypto.Poly1305.RISCV64.caller_enter_execution s 352).1]
  have input : (savedFrame s).reg 10#5 = (inputArea s).base := by
    simp (config := {decide := true}) [savedFrame, inputArea, CPU.reg, CPU.put,
      (Crypto.Poly1305.RISCV64.caller_enter_execution s 352).1]
  rcases List.mem_append.mp member with spill | later
  · obtain ⟨slot, within, rfl⟩ := List.mem_map.mp spill
    have fits := slotIndex slot within
    exact write (352 + 8 * slot.index) (by omega) (by omega)
  · change a ∈ dataEvents readInput (savedFrame s) ++ dataEvents writeOrdinate
      (execute readInput (savedFrame s)) at later
    rw [readInputData, writeOrdinateData, input, (readInput_effect (savedFrame s)).2.2.1, sp] at later
    rcases List.mem_append.mp later with read | store
    · obtain ⟨off, inSet, rfl⟩ := List.mem_map.mp read
      have fit : off + 8 ≤ 32 ∧ off % 8 = 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inSet
        rcases inSet with h | h | h | h <;> subst off <;> decide
      exact readGrant s (inputArea s) c.input c.inputAligned c.inputRead off fit.1 fit.2
    · obtain ⟨off, inSet, rfl⟩ := List.mem_map.mp store
      have fit : off + 8 ≤ 464 ∧ off % 8 = 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inSet
        rcases inSet with h | h | h | h <;> subst off <;> decide
      exact write off fit.1 fit.2

set_option maxRecDepth 16000 in
theorem DecoderGeometry.leaveData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (perm : ∀ p, state.mem.perm p = s.mem.perm p)
    (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) (a : Access)
    (present : a ∈ dataEvents (callerLeave 352) state) :
    a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  rw [caller_return_events] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have fit := slotIndex slot member
  unfold Crypto.Poly1305.RISCV64.frameSlotAddress
  rw [sp]
  exact readGrant state (frameArea s) c.frameRAM c.frameAlignment (fun p hit => (c.frameAccess perm read p hit).1)
    (352 + 8 * slot.index) (by change 352 + 8 * slot.index + 8 ≤ 464; omega) (by omega)


theorem executeKeepsRead (ops : List Op) (s : CPU) (p : Addr) (n : Nat)
    (permission : s.mem.canRead p n = true) : (execute ops s).mem.canRead p n = true := by
  induction ops generalizing s with
  | nil => exact permission
  | cons op rest ih => exact ih (op.step s) ((op.memory_grants s p n).2 permission)

set_option maxRecDepth 16000 in
theorem DecoderGeometry.checkedPermissions {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) :
    let checked := runRange (preparedInput (savedFrame s))
    checked.reg 2#5 = (frameArea s).base ∧
    (∀ p, checked.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.canRead p 1 = true → checked.mem.canRead p 1 = true) := by
  let checked := runRange (preparedInput (savedFrame s))
  have fit : (frameArea s).Valid := c.frameRAM.noWrap
  have sep : (frameArea s).Disjoint (inputArea s) := by
    intro p h
    apply c.stackInput p
    rw [frameInStorage] at h
    exact ⟨slice_inside c.stack.ram.noWrap (by change 272 + 464 ≤ 736; decide) (by decide) p h.1, h.2⟩
  have effects := rangeFromEntry_effect s fit c.input.noWrap sep
  have mem : checked.mem = (preparedInput (savedFrame s)).mem := effects.2.2.1
  have entry : execute (callerEnter 352 ++ readInput ++ writeOrdinate) s = preparedInput (savedFrame s) :=
    entryPrepared s
  refine ⟨effects.2.2.2, ?_, ?_⟩
  · intro p
    rw [mem, ← entry]
    exact Crypto.Poly1305.RISCV64.execute_perm _ _ _
  · intro p allowed
    rw [mem, ← entry]
    exact executeKeepsRead _ _ _ _ allowed

set_option maxRecDepth 16000 in
theorem DecoderGeometry.initData {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) :
    let s0 := runRange (preparedInput (savedFrame s))
    ∀ a ∈ dataEvents initConstants s0, a.permitted s0.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let prepared := runRange (preparedInput (savedFrame s))
  dsimp only
  intro a present
  obtain ⟨sp, perm, read⟩ := c.checkedPermissions
  change a ∈ dataEvents initConstants prepared at present
  rw [initConstantsData, show prepared.reg 2#5 = _ from sp] at present
  change a ∈ List.map (fun i : Nat => Access.write ((frameArea s).base + BitVec.ofNat 64 i) .double)
    [288, 296, 304, 312, 320, 328, 336, 344] at present
  obtain ⟨off, offsetMember, eventEq⟩ := List.mem_map.mp present
  subst a
  have fit : off + 8 ≤ 464 ∧ off % 8 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at offsetMember
    rcases offsetMember with h | h | h | h | h | h | h | h <;> subst off <;> decide
  exact writeGrant prepared (frameArea s) c.frameRAM c.frameAlignment (fun p hit => (c.frameAccess perm read p hit).2)
    off fit.1 fit.2

theorem rejectStatusKeeps (s : CPU) :
    (rejectStatus.step s).reg 2#5 = s.reg 2#5 ∧ (rejectStatus.step s).mem = s.mem := by
  simp (config := {decide := true}) [rejectStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance]

set_option maxHeartbeats 10000000 in
theorem rejectData_eq (state : CPU) :
    dataEvents (rejectStatus :: callerLeave 352) state = dataEvents (callerLeave 352) (rejectStatus.step state) := by
  change ([] : List Access) ++ dataEvents (callerLeave 352) (rejectStatus.step state) = _
  rfl

attribute [local irreducible] callerLeave rejectStatus in
set_option maxHeartbeats 1000000 in
theorem DecoderGeometry.rejectData {base : Addr} {root : BorrowScope} {s state : CPU}
    (c : DecoderGeometry base root s) (perm : ∀ p, state.mem.perm p = s.mem.perm p)
    (read : ∀ p, s.mem.canRead p 1 = true → state.mem.canRead p 1 = true)
    (sp : state.reg 2#5 = (frameArea s).base) :
    ∀ a ∈ dataEvents (rejectStatus :: callerLeave 352) state,
      a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  intro a present
  rw [rejectData_eq] at present
  obtain ⟨stack, mem⟩ := rejectStatusKeeps state
  have grants := c.leaveData (state := rejectStatus.step state)
    (fun p => by rw [mem]; exact perm p) (fun p h => by rw [mem]; exact read p h)
    (stack.trans sp) a present
  rwa [mem] at grants

theorem DecoderGeometry.rangeInvocation {base : Addr} {root : BorrowScope} {s : CPU}
    (c : DecoderGeometry base root s) (pc : s.pc = base) : RangeInvocation base root s := by
  have fromFrame (p : Addr) (h : (frameArea s).Contains p) : (storageArea s).Contains p := by
    rw [frameInStorage] at h
    exact slice_inside c.stack.ram.noWrap (by change 272 + 464 ≤ 736; decide) (by decide) p h
  obtain ⟨sp, perm, read⟩ := c.checkedPermissions
  exact {
    pc := pc
    even := by have := c.baseAligned; omega
    code := c.linked.wrapper
    permissions := c.rights
    frameFits := c.frameRAM.noWrap
    inputFits := c.input.noWrap
    frameInput := fun p h => c.stackInput p ⟨fromFrame p h.1, h.2⟩
    frameText := fun p h => c.stackCode _ (by simp [linkedAreas]) p ⟨fromFrame p h.1, h.2⟩
    entryData := c.entryData
    returnData := c.rejectData perm read sp }

end Crypto.Ed25519.PointDecode.RISCV64
