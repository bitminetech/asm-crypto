import Proofs.Ed25519PointDecode.ARM64Entry
import Proofs.Ed25519PointEncode.ARM64MultiplyCall

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64 Crypto.Baseline
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals enter_caller)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem savedRegister writeWords writeWords_outside read64_eq_of_cells
  writeWords_word writeWords_canWrite writeWords_canRead)

abbrev Addr := BitVec 64

def frameArea (s : State) : Region := ⟨s.sp - 448#64, 448⟩
def savedArea (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def inputArea (s : State) : Region := ⟨s.readReg64 .x0, 32⟩

def savedFrame (s : State) : State := runDecoded (callerEnter 352#12) s

structure RangeInvocation (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  localsAligned : ((s.sp - 448#64) &&& 15#64) == 0#64
  frameFits : (frameArea s).Valid
  inputFits : (inputArea s).Valid
  frameInput : (frameArea s).Disjoint (inputArea s)
  saveWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saveRead : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputRead : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  ordinateWrite : ∀ i : Fin 4, s.mem.canWrite (s.sp - 448#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem savedArea_slice (s : State) : savedArea s = slice (frameArea s) 352 96 := by
  unfold savedArea slice frameArea
  congr 1
  bv_omega

theorem savedFrame_shape (s : State) (c : RangeInvocation s) :
    (savedFrame s).pc = s.pc + 32#64 ∧ (savedFrame s).sp = (frameArea s).base ∧
    (savedFrame s).status = s.status ∧ (savedFrame s).readReg64 .x0 = s.readReg64 .x0 ∧
    (savedFrame s).mem = frameMem s 96#64 := by
  rw [show savedFrame s = reserveLocals (enteredState s 96#64) 352#12 from
    enter_caller s 352#12 c.aligned c.frameAligned c.saveWrite]
  simp (config := { decide := true }) [reserveLocals, enteredState, frameArea,
    State.advancePC, State.setPC, State.setMem, State.writeReg64, State.writeReg,
    State.readReg64, State.readReg, RegFile.read, RegFile.write, Reg.x0, BitVec.add_assoc]
  bv_omega

theorem savedFrame_frame (s : State) (c : RangeInvocation s) (p : Addr)
    (outside : ¬ (savedArea s).Contains p) : (savedFrame s).mem.cells p = s.mem.cells p := by
  have valid : (savedArea s).Valid := by
    rw [savedArea_slice]
    exact slice_valid c.frameFits (by change 352 + 96 ≤ 448; decide) (by decide)
  rw [(savedFrame_shape s c).2.2.2.2, frameMem]
  exact writeWords_outside _ _ _ _ p (caller_outside_delta _ valid p outside)

def canonicalInteger (s : State) : Nat :=
  let ptr := s.readReg64 .x0
  assemble (s.mem.read64 ptr).toNat (s.mem.read64 (ptr + 8#64)).toNat
    (s.mem.read64 (ptr + 16#64)).toNat (s.mem.read64 (ptr + 24#64)).toNat

theorem savedFrame_integer (s : State) (c : RangeInvocation s) :
    canonicalInteger (savedFrame s) = canonicalInteger s := by
  have ptr := (savedFrame_shape s c).2.2.2.1
  have word (i : Fin 4) :
      (savedFrame s).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    have here : (inputArea s).Contains
        ((s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) + BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.inputFits _
        (by change 8 * i.val + j.val < 32; have := i.isLt; have := j.isLt; omega)
    apply savedFrame_frame s c
    intro saved
    rw [savedArea_slice] at saved
    exact c.frameInput _ ⟨slice_inside c.frameFits (by change 352 + 96 ≤ 448; decide) (by decide) _ saved, here⟩
  have equal (o : Nat) (i : Fin 4) (io : 8 * i.val = o) :
      (savedFrame s).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 o) =
      s.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 o) := io ▸ word i
  simp only [canonicalInteger, ptr]
  rw [show (savedFrame s).mem.read64 (s.readReg64 .x0) = _ by
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using equal 0 0 rfl,
    equal 8 1 rfl, equal 16 2 rfl, equal 24 3 rfl]

theorem savedFrame_inputRead (s : State) (c : RangeInvocation s) (i : Fin 4) :
    (savedFrame s).mem.canRead ((savedFrame s).readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have shape := savedFrame_shape s c
  rw [shape.2.2.2.1, shape.2.2.2.2, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (c.inputRead i)

theorem savedFrame_ordinateWrite (s : State) (c : RangeInvocation s) (i : Fin 4) :
    (savedFrame s).mem.canWrite ((savedFrame s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have shape := savedFrame_shape s c
  rw [shape.2.1, shape.2.2.2.2, frameMem, writeWords_canWrite]
  exact c.ordinateWrite i

theorem rangeFromEntry_effect (s : State) (c : RangeInvocation s) :
    let prepared := preparedInput (savedFrame s)
    (prepared.readReg64 .x20).toNat = canonicalInteger s / 2 ^ 255 ∧
    (runRange prepared).pc =
      s.pc + (if PointEncode.prime ≤ canonicalInteger s % 2 ^ 255 then 712#64 else 92#64) ∧
    (runRange prepared).mem = prepared.mem ∧ (runRange prepared).sp = (frameArea s).base ∧
    (runRange prepared).status = s.status := by
  obtain ⟨pc, stack, status, _, _⟩ := savedFrame_shape s c
  have h := preparedInput_range (savedFrame s)
    (by simpa using savedFrame_inputRead s c 0) (savedFrame_inputRead s c 1)
    (savedFrame_inputRead s c 2) (savedFrame_inputRead s c 3)
    (by simpa only [State.spAligned, stack, frameArea] using c.localsAligned)
    (by simpa using savedFrame_ordinateWrite s c 0) (savedFrame_ordinateWrite s c 1)
    (savedFrame_ordinateWrite s c 2) (savedFrame_ordinateWrite s c 3)
  change ((preparedInput (savedFrame s)).readReg64 .x20).toNat =
      canonicalInteger (savedFrame s) / 2 ^ 255 ∧
    (runRange (preparedInput (savedFrame s))).pc = (savedFrame s).pc + (if PointEncode.prime ≤
      canonicalInteger (savedFrame s) % 2 ^ 255 then 680#64 else 60#64) ∧ _ at h
  rw [savedFrame_integer s c, pc, stack, status] at h
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]

def ordinateWord (s : State) (i : Nat) : Addr :=
  s.readReg64 (.gpr (BitVec.ofNat 5 (9 + i)))

set_option maxHeartbeats 1000000 in
theorem preparedInput_memory (s : State) (c : RangeInvocation s) :
    (preparedInput (savedFrame s)).mem =
      writeWords (savedFrame s).mem (frameArea s).base (ordinateWord (runDecoded readInput (savedFrame s))) 4 := by
  let start := savedFrame s
  let ready := runDecoded readInput start
  have started := savedFrame_shape s c
  obtain ⟨_, mem, stack, _⟩ := readInput_effect start
    (by simpa using savedFrame_inputRead s c 0) (savedFrame_inputRead s c 1)
    (savedFrame_inputRead s c 2) (savedFrame_inputRead s c 3)
  change ready.mem = (savedFrame s).mem at mem
  have pointed : ready.sp = (frameArea s).base := stack.trans started.2.1
  obtain ⟨_, _, _, _, writes⟩ := writeOrdinate_effect ready
    (by simpa only [State.spAligned, pointed, frameArea] using c.localsAligned)
    (by simpa [pointed, mem, started.2.1] using savedFrame_ordinateWrite s c 0)
    (by simpa only [pointed, mem, started.2.1] using savedFrame_ordinateWrite s c 1)
    (by simpa only [pointed, mem, started.2.1] using savedFrame_ordinateWrite s c 2)
    (by simpa only [pointed, mem, started.2.1] using savedFrame_ordinateWrite s c 3)
  change (runDecoded writeOrdinate ready).mem =
    writeWords (savedFrame s).mem (frameArea s).base (ordinateWord ready) 4
  rw [writes, pointed, mem]
  simp only [writeWords, ordinateWord, Nat.reduceMul, Nat.reduceAdd]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem savedSlotAddress (s : State) (i : Nat) :
    (frameArea s).base + 352#64 + BitVec.ofNat 64 (8 * i) =
      (savedArea s).base + BitVec.ofNat 64 (8 * i) := by
  unfold frameArea savedArea
  bv_omega

theorem rangeRejectedFromEntry_effect (s : State) (c : RangeInvocation s)
    (outOfRange : PointEncode.prime ≤ canonicalInteger s % 2 ^ 255) :
    let checked := runRange (preparedInput (savedFrame s))
    let out := runDecoded (rejectStatus :: callerLeave 352#12) checked
    checked.pc = s.pc + 712#64 ∧ out.pc = s.readReg64 .lr ∧
    out.readReg64 .x0 = 5#64 ∧ out.sp = s.sp ∧ out.status = s.status ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
    ∀ p, ¬ (frameArea s).Contains p → out.mem.cells p = s.mem.cells p := by
  let checked := runRange (preparedInput (savedFrame s))
  obtain ⟨_, pc, mem, sp, live⟩ := rangeFromEntry_effect s c
  have savedRead (i : Fin 12) : checked.mem.canRead
      (checked.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem, sp, savedSlotAddress, preparedInput_memory s c, (savedFrame_shape s c).2.2.2.2, frameMem]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (c.saveRead i))
  have savedAligned : (((checked.sp + 352#64) &&& 15#64) == 0#64) = true := by
    rw [sp, show (frameArea s).base + 352#64 = s.sp - 96#64 by unfold frameArea; bv_omega, c.frameAligned]
    decide
  have kept (i : Fin 12) : checked.mem.read64
      (checked.sp + 352#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [mem, sp, preparedInput_memory s c]
    calc
      _ = (savedFrame s).mem.read64 ((frameArea s).base + 352#64 + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
          ← show BitVec.ofNat 64 352 = 352#64 from rfl, ← BitVec.ofNat_add]
        apply writeWords_outside
        rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
        omega
      _ = _ := by
        rw [savedSlotAddress, (savedFrame_shape s c).2.2.2.2, frameMem]
        exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  obtain ⟨returned, memory, running, status, stack, regs⟩ :=
    rejectReturn_effect checked savedAligned savedRead
  refine ⟨by simpa only [if_pos outOfRange] using pc,
    returned.trans (kept 1), status, ?_, running.trans live,
    fun i => (regs i).trans (kept i), ?_⟩
  · rw [stack, sp]
    unfold frameArea
    bv_omega
  · intro p away
    rw [memory, mem, preparedInput_memory s c]
    have outside := caller_outside_delta _ c.frameFits p away
    exact (writeWords_outside _ _ _ _ _ (by change 448 ≤ _ at outside; omega)).trans
      (savedFrame_frame s c p (fun hit => away
        (slice_inside c.frameFits (by change 352 + 96 ≤ 448; decide) (by decide) _
          (savedArea_slice s ▸ hit))))

end Crypto.Ed25519.PointDecode.ARM64
