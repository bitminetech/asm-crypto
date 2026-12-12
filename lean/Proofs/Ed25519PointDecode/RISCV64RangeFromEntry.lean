import Proofs.Ed25519PointDecode.RISCV64SailBoundary
import Proofs.Ed25519PointEncode.ARM64MultiplyCall

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction CallerText BorrowedSailTrace)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (callerEnter execute caller_enter_execution reservedStack savedBase
  caller_enter_saved callerLeave execute_append execute_perm dataEvents)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside read8_of_cell allPerm_true_iff)

def frameArea (s : CPU) : Region := ⟨s.reg 2#5 - 464#64, 464⟩
def saveArea (s : CPU) : Region := ⟨savedBase s, 104⟩
def ordinateArea (s : CPU) : Region := ⟨s.reg 2#5 - 464#64, 32⟩
def inputArea (s : CPU) : Region := ⟨s.reg 10#5, 32⟩

def savedFrame (s : CPU) : CPU := execute (callerEnter 352) s

theorem saveArea_inside {s : CPU} (valid : (frameArea s).Valid) :
    ∀ p, (saveArea s).Contains p → (frameArea s).Contains p := by
  have address : (saveArea s).base = (frameArea s).base + 352#64 := by
    unfold saveArea savedBase frameArea
    simp only
    bv_omega
  let fragment := Crypto.Ed25519.PointEncode.ARM64.slice (frameArea s) 352 104
  have same : saveArea s = fragment := by
    unfold fragment Crypto.Ed25519.PointEncode.ARM64.slice
    rw [← address]
    rfl
  rw [same]
  exact Crypto.Ed25519.PointEncode.ARM64.slice_inside valid (by change 352 + 104 ≤ 464; decide) (by decide)

theorem saveArea_valid {s : CPU} (valid : (frameArea s).Valid) : (saveArea s).Valid := by
  have address : (saveArea s).base = (frameArea s).base + 352#64 := by
    unfold saveArea savedBase frameArea
    simp only
    bv_omega
  have sub := Crypto.Ed25519.PointEncode.ARM64.slice_valid (off := 352) (count := 104)
    valid (by change 352 + 104 ≤ 464; decide) (by decide)
  change ((frameArea s).base + 352#64).toNat + 104 ≤ 2 ^ 64 at sub
  change (saveArea s).base.toNat + 104 ≤ 2 ^ 64
  rw [address]
  exact sub

theorem savedFrame_outside {s : CPU} (valid : (frameArea s).Valid)
    {p : Addr} (away : ¬ (saveArea s).Contains p) :
    (savedFrame s).mem.cells p = s.mem.cells p := by
  have mem := (caller_enter_execution s 352).2.2
  rw [savedFrame, mem]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (saveArea_valid valid) p away)

theorem savedFrame_input {s : CPU} (valid : (frameArea s).Valid)
    (inputValid : (inputArea s).Valid) (separate : (frameArea s).Disjoint (inputArea s))
    (i : Fin 4) :
    (savedFrame s).mem.read64 ((inputArea s).base + BitVec.ofNat 64 (i.val * 8)) =
      s.mem.read64 ((inputArea s).base + BitVec.ofNat 64 (i.val * 8)) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have here := caller_region_contains_offset _ inputValid (i.val * 8 + j.val)
    (by change i.val * 8 + j.val < 32; have := i.isLt; have := j.isLt; omega)
  exact savedFrame_outside valid (fun hit => separate _ ⟨saveArea_inside valid _ hit, here⟩)

private theorem savedFrame_inputPtr (s : CPU) : (savedFrame s).reg 10#5 = s.reg 10#5 := by
  have regs := (caller_enter_execution s 352).1
  simp (config := { decide := true }) [savedFrame, CPU.reg, regs, CPU.put]

private theorem savedFrame_stack (s : CPU) : (savedFrame s).reg 2#5 = (frameArea s).base := by
  have regs := (caller_enter_execution s 352).1
  simp (config := { decide := true }) [savedFrame, frameArea, CPU.reg, regs, CPU.put, reservedStack]

def canonicalInteger (s : CPU) : Nat :=
  let ptr := s.reg 10#5
  assemble (s.mem.read64 ptr).toNat (s.mem.read64 (ptr + 8#64)).toNat
    (s.mem.read64 (ptr + 16#64)).toNat (s.mem.read64 (ptr + 24#64)).toNat

theorem savedFrame_integer {s : CPU} (valid : (frameArea s).Valid)
    (inputValid : (inputArea s).Valid) (separate : (frameArea s).Disjoint (inputArea s)) :
    canonicalInteger (savedFrame s) = canonicalInteger s := by
  have a := savedFrame_input valid inputValid separate ⟨0, by decide⟩
  have b := savedFrame_input valid inputValid separate ⟨1, by decide⟩
  have c := savedFrame_input valid inputValid separate ⟨2, by decide⟩
  have d := savedFrame_input valid inputValid separate ⟨3, by decide⟩
  change (savedFrame s).mem.read64 (s.reg 10#5 + 0#64) = s.mem.read64 (s.reg 10#5 + 0#64) at a
  change (savedFrame s).mem.read64 (s.reg 10#5 + 8#64) = s.mem.read64 (s.reg 10#5 + 8#64) at b
  change (savedFrame s).mem.read64 (s.reg 10#5 + 16#64) = s.mem.read64 (s.reg 10#5 + 16#64) at c
  change (savedFrame s).mem.read64 (s.reg 10#5 + 24#64) = s.mem.read64 (s.reg 10#5 + 24#64) at d
  simp only [BitVec.add_zero] at a
  simp only [canonicalInteger, savedFrame_inputPtr, a, b, c, d]

theorem rangeFromEntry_effect (s : CPU) (valid : (frameArea s).Valid)
    (inputValid : (inputArea s).Valid) (separate : (frameArea s).Disjoint (inputArea s)) :
    let t := preparedInput (savedFrame s)
    (t.reg 9#5).toNat = canonicalInteger s / 2 ^ 255 ∧
    (runRange t).pc = s.pc + (if PointEncode.prime ≤ canonicalInteger s % 2 ^ 255 then 556#64 else 88#64) ∧
    (runRange t).mem = t.mem ∧ (runRange t).reg 2#5 = (frameArea s).base := by
  have packed := savedFrame_integer valid inputValid separate
  have pc : (savedFrame s).pc = s.pc + 28#64 := (caller_enter_execution s 352).2.1
  have h := preparedInput_range (savedFrame s)
  change ((preparedInput (savedFrame s)).reg 9#5).toNat =
      canonicalInteger (savedFrame s) / 2 ^ 255 ∧
    (runRange (preparedInput (savedFrame s))).pc = (savedFrame s).pc + (if PointEncode.prime ≤
      canonicalInteger (savedFrame s) % 2 ^ 255 then 528#64 else 60#64) ∧ _ at h
  rw [packed, pc, savedFrame_stack] at h
  obtain ⟨sign, next, frame, stack⟩ := h
  refine ⟨sign, ?_, frame, stack⟩
  rw [next]
  split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ordinateArea_valid {s : CPU} (valid : (frameArea s).Valid) : (ordinateArea s).Valid := by
  have h := Crypto.Ed25519.PointEncode.ARM64.slice_valid (off := 0) (count := 32)
    valid (by change 0 + 32 ≤ 464; decide) (by decide)
  simpa only [Crypto.Ed25519.PointEncode.ARM64.slice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

theorem ordinateArea_inside {s : CPU} (valid : (frameArea s).Valid) :
    ∀ p, (ordinateArea s).Contains p → (frameArea s).Contains p := by
  have h := Crypto.Ed25519.PointEncode.ARM64.slice_inside (off := 0) (count := 32)
    valid (by change 0 + 32 ≤ 464; decide) (by decide)
  simpa only [Crypto.Ed25519.PointEncode.ARM64.slice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

private theorem savedOrdinateDisjoint {s : CPU} (valid : (frameArea s).Valid) :
    (ordinateArea s).Disjoint (saveArea s) := by
  have h := Crypto.Ed25519.PointEncode.ARM64.disjointSlices (lo := 0) (lowCount := 32)
    (hi := 352) (highCount := 104) valid (by change 0 + 32 ≤ 464; decide)
    (by change 352 + 104 ≤ 464; decide) (by decide) (by decide) (by decide)
  have saved : saveArea s = Crypto.Ed25519.PointEncode.ARM64.slice (frameArea s) 352 104 := by
    have address : (saveArea s).base = (frameArea s).base + 352#64 := by
      unfold saveArea savedBase frameArea
      simp only
      bv_omega
    exact (show saveArea s = ⟨(saveArea s).base, 104⟩ from rfl).trans
      (congrArg (fun b => (⟨b, 104⟩ : Region)) address)
  rw [saved]
  simpa only [Crypto.Ed25519.PointEncode.ARM64.slice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h

theorem preparedInput_outside {s : CPU} (valid : (frameArea s).Valid)
    (p : Addr) (away : ¬ (ordinateArea s).Contains p) :
    (preparedInput (savedFrame s)).mem.cells p = (savedFrame s).mem.cells p := by
  let ready := execute readInput (savedFrame s)
  obtain ⟨_, stable, sp, _⟩ := readInput_effect (savedFrame s)
  have stack : ready.reg 2#5 = (ordinateArea s).base := sp.trans (savedFrame_stack s)
  have writes := (writeOrdinate_effect ready).2.2
  change (preparedInput (savedFrame s)).mem = _ at writes
  rw [writes, stack, stable]
  have offset (k : Nat) (fits : k + 8 ≤ 32) :
      8 ≤ (p - ((ordinateArea s).base + BitVec.ofNat 64 k)).toNat := by
    apply caller_outside_delta (Crypto.Ed25519.PointEncode.ARM64.slice (ordinateArea s) k 8)
      (Crypto.Ed25519.PointEncode.ARM64.slice_valid (ordinateArea_valid valid) fits (by decide))
    exact fun hit => away (Crypto.Ed25519.PointEncode.ARM64.slice_inside (ordinateArea_valid valid) fits (by decide) p hit)
  rw [write64_cells_outside _ _ _ _ (offset 24 (by decide)),
    write64_cells_outside _ _ _ _ (offset 16 (by decide)),
    write64_cells_outside _ _ _ _ (offset 8 (by decide))]
  have first := offset 0 (by decide)
  simp only [BitVec.add_zero] at first
  exact write64_cells_outside _ _ _ _ first

def rejectedFromEntry (s : CPU) : CPU := rejectAfterRange (preparedInput (savedFrame s))

set_option maxHeartbeats 3000000 in
theorem rangeRejectedFromEntry_effect (s : CPU)
    (valid : (frameArea s).Valid) (inputValid : (inputArea s).Valid)
    (separate : (frameArea s).Disjoint (inputArea s)) :
    let t := rejectedFromEntry s
    t.pc = s.reg 1#5 &&& ~~~(1#64) ∧
    t.reg 10#5 = 5#64 ∧ t.reg 2#5 = s.reg 2#5 ∧
    (∀ i : Fin 13, t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    ∀ p, ¬ (frameArea s).Contains p → t.mem.cells p = s.mem.cells p := by
  let prepared := preparedInput (savedFrame s)
  let guarded := runRange prepared
  obtain ⟨_, _, guardMem, guardSP⟩ := rangeFromEntry_effect s valid inputValid separate
  obtain ⟨pc, mem, status, stack, slots⟩ := rejectReturn_effect guarded
  have slotAddress (i : Nat) :
      guarded.reg 2#5 + BitVec.ofNat 64 (352 + 8 * i) = savedBase s + BitVec.ofNat 64 (8 * i) := by
    change (runRange prepared).reg 2#5 = (frameArea s).base at guardSP
    rw [guardSP, BitVec.ofNat_add]
    unfold frameArea savedBase
    simp only
    bv_omega
  have preserved (i : Fin 13) :
      guarded.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
    rw [guardMem]
    refine (read64_eq_of_cells _ ?_).trans (caller_enter_saved s 352 i)
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply preparedInput_outside valid
    intro hit
    have here := caller_region_contains_offset (saveArea s) (saveArea_valid valid) (8 * i.val + j.val)
      (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
    exact savedOrdinateDisjoint valid _ ⟨hit, here⟩
  refine ⟨pc.trans ?_, status, stack.trans ?_, ?_, ?_⟩
  · rw [show guarded.reg 2#5 + 352#64 = savedBase s by simpa using slotAddress 0]
    have value := preserved ⟨0, by decide⟩
    change guarded.mem.read64 (savedBase s + 0#64) = s.reg 1#5 at value
    rw [BitVec.add_zero] at value
    exact congrArg (· &&& ~~~(1#64)) value
  · rw [guardSP]
    unfold frameArea
    simp only
    bv_omega
  · intro i
    let slot := Crypto.HMACSHA256.RISCV64.frameSlot i.val
    have member : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots :=
      Crypto.HMACSHA256.RISCV64.frameSlot_mem i
    have index : slot.index = i.val := Crypto.HMACSHA256.RISCV64.frameSlot_index i
    have read := slots slot member
    unfold Crypto.Poly1305.RISCV64.frameSlotAddress Crypto.Poly1305.RISCV64.savedOffset at read
    rw [index, slotAddress] at read
    exact read.trans (preserved i)
  · intro p away
    rw [rejectedFromEntry, rejectAfterRange, mem, guardMem]
    exact (preparedInput_outside valid p (fun hit => away (ordinateArea_inside valid p hit))).trans
      (savedFrame_outside valid (fun hit => away (saveArea_inside valid p hit)))

theorem preparedInput_value (s : CPU) :
    let t := preparedInput s
    t.pc = s.pc + 36#64 ∧ (t.reg 31#5).toNat < 2 ^ 63 ∧
    guardedOrdinate t = canonicalInteger s % 2 ^ 255 := by
  obtain ⟨pcRead, _, _, _, aRead, bRead, cRead, dRead, _⟩ := readInput_effect s
  obtain ⟨pcWrite, regs, _⟩ := writeOrdinate_effect (execute readInput s)
  have sameReg (r : BitVec 5) :
      (preparedInput s).reg r = (execute readInput s).reg r := by
    simp only [preparedInput, CPU.reg, regs]
  refine ⟨?_, ?_, ?_⟩
  · simp only [preparedInput, pcWrite, pcRead, BitVec.add_assoc, BitVec.reduceAdd]
  · rw [sameReg, dRead, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    omega
  · simp only [guardedOrdinate, canonicalInteger, sameReg, aRead, bRead, cRead, dRead,
      ← (split_top _ _ _ _).2]

theorem preparedInput_frame {s : CPU} (valid : (frameArea s).Valid)
    (p : Addr) (away : ¬ (frameArea s).Contains p) :
    (preparedInput (savedFrame s)).mem.cells p = s.mem.cells p :=
  (preparedInput_outside valid p (fun hit => away (ordinateArea_inside valid p hit))).trans
    (savedFrame_outside valid (fun hit => away (saveArea_inside valid p hit)))

theorem entryPrepared (s : CPU) :
    execute (callerEnter 352 ++ readInput ++ writeOrdinate) s = preparedInput (savedFrame s) := by
  rw [execute_append, execute_append]
  rfl

structure RangeInvocation (base : Addr) (scope : BorrowScope) (s : CPU) : Prop where
  pc : s.pc = base
  even : base.toNat % 2 = 0
  code : CallerText linkedText base 590 s
  permissions : ScopedPermissions scope s.mem
  frameFits : (frameArea s).Valid
  inputFits : (inputArea s).Valid
  frameInput : (frameArea s).Disjoint (inputArea s)
  frameText : (frameArea s).Disjoint ⟨base, 590⟩
  entryData : ∀ a ∈ dataEvents (callerEnter 352 ++ readInput ++ writeOrdinate) s,
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2
  returnData : ∀ a ∈ dataEvents (rejectStatus :: callerLeave 352)
      (runRange (preparedInput (savedFrame s))),
    a.permitted (runRange (preparedInput (savedFrame s))).mem = true ∧ RAMWindow a.span.1 a.span.2

set_option maxHeartbeats 3000000 in
theorem preparedStack (s : CPU) :
    (preparedInput (savedFrame s)).reg 2#5 = localStack s := by
  have write := (writeOrdinate_effect (execute readInput (savedFrame s))).2.1
  have first := (readInput_effect (savedFrame s)).2.2.1
  calc
    _ = (execute readInput (savedFrame s)).reg 2#5 := by simp only [preparedInput, CPU.reg, write]
    _ = (savedFrame s).reg 2#5 := first
    _ = _ := by
      simp only [savedFrame, CPU.reg, (caller_enter_execution s 352).1]
      change (s.put 2#5 (Crypto.Poly1305.RISCV64.reservedStack s 352)).reg 2#5 = _
      rw [Crypto.RISCV64.reg_put]
      rfl

def originalGuard (s : CPU) : List Part := guardParts (guardWords (preparedInput (savedFrame s)))

theorem originalGuard_paired {base : Addr} {left right : BorrowScope} {s t : CPU}
    (a : RangeInvocation base left s) (b : RangeInvocation base right t)
    (same : canonicalInteger s = canonicalInteger t) : originalGuard s = originalGuard t := by
  apply congrArg guardParts
  apply words_injective
  change guardedOrdinate (preparedInput (savedFrame s)) = guardedOrdinate (preparedInput (savedFrame t))
  rw [(preparedInput_value (savedFrame s)).2.2, (preparedInput_value (savedFrame t)).2.2,
    savedFrame_integer a.frameFits a.inputFits a.frameInput,
    savedFrame_integer b.frameFits b.inputFits b.frameInput, same]

theorem rangeRejectionFromOriginalSail {base : Addr} {scope : BorrowScope} {s : CPU}
    (c : RangeInvocation base scope s) (outsideField : PointEncode.prime ≤ canonicalInteger s % 2 ^ 255)
    (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events next actual,
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m s events next actual ∧
      StateAgrees next actual ∧ SystemRegistersAgree m next ∧ events.length ≤ 128 ∧
      (∃ serial, BorrowedSailTrace scope.protected s events serial ∧ BorrowAgreement scope.protected serial actual) ∧
      actual.pc = s.reg 1#5 &&& ~~~(1#64) ∧ actual.reg 10#5 = 5#64 ∧ actual.reg 2#5 = s.reg 2#5 ∧
      (∀ i : Fin 13, actual.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
        s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
      (∀ p, scope.protected p → ¬ (frameArea s).Contains p → actual.mem.cells p = s.mem.cells p) ∧
      PublicTrace base s ([.control .entry] ++ originalGuard s ++ [.control .reject]) events := by
  let prepared := preparedInput (savedFrame s)
  have ranEntry := entrySailPath c.code c.pc (c.pc.symm ▸ c.even) c.permissions c.entryData
  dsimp only at ranEntry
  rw [entryPrepared] at ranEntry
  obtain ⟨atGuard, masked, value⟩ := preparedInput_value (savedFrame s)
  have guardSite : prepared.pc = base + 64#64 := by
    rw [atGuard, show (savedFrame s).pc = _ from (caller_enter_execution s 352).2.1,
      c.pc, BitVec.add_assoc]
    rfl
  have perm (p : Addr) : prepared.mem.perm p = s.mem.perm p := by
    change (preparedInput (savedFrame s)).mem.perm p = s.mem.perm p
    rw [← entryPrepared]
    exact execute_perm _ _ _
  have linked : CallerText linkedText base 590 prepared := by
    refine ⟨?_, c.code.ram, ?_, c.code.length⟩
    · intro j small
      have fit : j < 590 := lt_of_lt_of_le small c.code.length
      have region := caller_region_contains_offset ⟨base, 590⟩ c.code.ram.noWrap j fit
      have byte := read8_of_cell _ (preparedInput_frame c.frameFits _
        (fun hit => c.frameText _ ⟨hit, region⟩))
      change (UInt8.ofBitVec (prepared.mem.read8 (base + BitVec.ofNat 64 j))) = _
      rw [byte]
      exact c.code.loaded j small
    · apply (allPerm_true_iff _ _ _ _).mpr
      intro j fit
      rw [perm]
      exact (allPerm_true_iff _ _ _ _).mp c.code.exec j fit
  have field : PointEncode.prime ≤ guardedOrdinate prepared := by
    rw [value, savedFrame_integer c.frameFits c.inputFits c.frameInput]
    exact outsideField
  obtain ⟨suffix, rejected, tailCount, observed⟩ := rangeRejectSailPath linked guardSite c.even (c.permissions.preserved perm)
    masked field c.returnData (preparedStack s)
  obtain ⟨next, actual, run, agree, protect, sys⟩ :=
    (ranEntry.append rejected).schedule env tick s (BorrowAgreement.refl _ _) m board view
  obtain ⟨pc, status, stack, saved, memory⟩ :=
    rangeRejectedFromEntry_effect s c.frameFits c.inputFits c.frameInput
  change BorrowAgreement scope.protected (rejectedFromEntry s) actual at protect
  have keep (r : BitVec 5) : actual.reg r = (rejectedFromEntry s).reg r := by
    simp only [CPU.reg, protect.registers]
  refine ⟨_, next, actual, run, agree, sys, ?_, ⟨_, ranEntry.append rejected, protect⟩, protect.pc.symm.trans pc,
    (keep _).trans status, (keep _).trans stack, fun i => (keep _).trans (saved i), ?_, ?_⟩
  · simp only [List.length_append, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
    have head : (Crypto.Poly1305.RISCV64.callerEnter 352 ++ readInput ++ writeOrdinate).length ≤ 64 := by decide +kernel
    simp only [List.length_append] at head
    omega
  · intro p owned outside
    exact (protect.memory p owned).symm.trans (memory p outside)
  · simpa only [List.append_assoc] using (entryObserved c.pc).append observed

end Crypto.Ed25519.PointDecode.RISCV64
