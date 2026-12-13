import Proofs.HMACSHA256.ARM64AcceleratedKeyPrelude

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

private theorem profile_compatible (fast : Bool) (os : System) : CopyCompatible .key (armKey os fast) := by
  constructor <;> intro wide <;> cases wide <;> cases fast <;> cases os <;> decide +kernel

private theorem short_guard_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0x2c 3 = decodeRange key 0x2c 3 := by
  cases fast <;> cases os <;> decide +kernel

private theorem short_setup_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0x38 2 = decodeRange key 0x38 2 := by
  cases fast <;> cases os <;> decide +kernel

private theorem short_jump_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0x6c 2 = decodeRange key 0x6c 2 := by
  cases fast <;> cases os <;> decide +kernel

private theorem short_return_decode (fast : Bool) (os : System) :
    decodeRange (armKey os fast) 0x78 7 = decodeRange key 0x78 7 := by
  cases fast <;> cases os <;> decide +kernel

def acceleratedKeyShortTrace (keyBase : Addr) (s : Arm64.State) (input : ByteList) :
    List InstructionObservation :=
  acceleratedKeyClearTrace keyBase s ++
    keyShortEvents (acceleratedKeyModelBase keyBase) (s.sp - 96#64) (s.readReg64 .x0) (s.readReg64 .x1) input ++
    acceleratedKeyReturnTrace keyBase s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem profile_key_short_first_return (fast : Bool) (os : System) (keyBase : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller fast os keyBase s.cpu input extent authority) (short : input.bytes.size ≤ 64) :
    ∃ out : Crypto.ARM64.CallFrame.State, ∃ events,
      RoutineLocalSteps (programAt (armKey os fast) keyBase) s.cpu events out.cpu ∧
      events.length = 28 + 6 * (input.bytes.size / 8) + 5 * (input.bytes.size % 8) ∧
      events = acceleratedKeyShortTrace keyBase s.cpu input ∧
      out.cpu.sp = s.cpu.sp ∧ out.cpu.pc = s.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
      out.cpu.readReg64 .x0 = 0 ∧ out.fpcr = s.fpcr ∧ keyPlatform out.cpu = keyPlatform s.cpu ∧
      (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)) ∧
      (∀ i : Fin 64, out.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) =
        (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, ¬ (profileKeyFrame fast s.cpu).Contains p → ¬ (keyOutput s.cpu).Contains p →
        out.cpu.mem.cells p = s.cpu.mem.cells p) := by
  obtain ⟨cleared, _, first, firstLength, firstTrace, ready⟩ := profile_key_clear fast os keyBase s.cpu input extent authority caller
  let imageBase := acceleratedKeyModelBase keyBase
  have actualBase : routineAddress imageBase key = keyBase := accelerated_key_model_base keyBase
  have extentFits : input.offset + input.bytes.size ≤ extent := by
    have := caller.layout.2.2.1
    have := caller.layout.2.2.2
    have := caller.fits
    omega
  have header : 24 ≤ extent := by
    have := caller.layout.1
    omega
  have readable (off n : Nat) (fits : off + n ≤ extent) :
      cleared.mem.canRead (cleared.readReg64 .x0 + BitVec.ofNat 64 off) n = true := by
    rw [ready.source]
    exact ready.grants.read _ _ (caller_region_read _ _ caller.inputValid (fun p h => (caller.inputRead p h).2) off n fits)
  have writable (off n : Nat) (fits : off + n ≤ 64) :
      cleared.mem.canWrite (cleared.readReg64 .x1 + BitVec.ofNat 64 off) n = true := by
    rw [ready.dest, ready.grants.write]
    exact caller_region_write _ _ caller.outputValid (fun p h => (caller.outputWrite p h).2) off n fits
  have apart (i : Nat) (hi : i < input.bytes.size) :
      input.bytes.size ≤ (cleared.readReg64 .x0 + BitVec.ofNat 64 (input.offset + i) - cleared.readReg64 .x1).toNat := by
    rw [ready.source, ready.dest]
    have inside := caller_region_contains_offset _ caller.inputValid (input.offset + i)
      (by change input.offset + i < extent; omega)
    have out := caller_outside_delta _ caller.outputValid _
      (fun h => caller.outputInput _ ⟨h, inside⟩)
    exact short.trans out
  have bodyPC : cleared.pc = routineAddress imageBase key + 0x2c#64 := by rw [actualBase]; exact ready.pc
  have loaded : (programAt (armKey os fast) (routineAddress imageBase key)).CodeLoaded cleared.mem := by
    rw [actualBase]
    exact ready.loaded
  obtain ⟨copied, motion, bodyLength, pc, live, status, bytes, kept, nv, nonMem⟩ :=
    short_key_after_clear_routine imageBase (armKey os fast) (profile_compatible fast os)
      (short_guard_decode fast os) (short_setup_decode fast os) (short_jump_decode fast os) cleared input bodyPC loaded ready.live short
      ready.encoding.count ready.encoding.offset (readable 16 8 header) (readable 8 8 (by omega))
      (fun i hi => ready.encoding.bytes ⟨i, hi⟩) (fun i _ => ready.zero i) apart
      (fun w i hi => readable (input.offset + i) (copyWidth w).bytes (by omega))
      (fun w i hi => writable i (copyWidth w).bytes (by omega))
  rw [actualBase] at motion pc
  have keeps (p : Addr) (outside : ¬ (keyOutput s.cpu).Contains p) :
      copied.mem.cells p = cleared.mem.cells p := by
    apply kept
    rw [ready.dest]
    exact short.trans (caller_outside_delta _ caller.outputValid p outside)
  have sp : copied.sp = cleared.sp := by
    have h := congrArg Arm64.State.sp nonMem
    exact h
  let save := regionSlice (profileKeyFrame fast s.cpu) (profileKeySpillOffset fast) 96
  have workValid : (profileKeyFrame fast s.cpu).Valid := stackRegion_valid _ _ caller.available
  have fits : profileKeySpillOffset fast + 96 ≤ (profileKeyFrame fast s.cpu).bytes := (profileKeySpillEnd fast).le
  have saveBase : save.base = cleared.sp := by
    rw [ready.stack]
    exact profileKeySpillBase fast s.cpu
  have saveValid : save.Valid := regionSlice_valid _ _ _ workValid fits
  have saveOutside (p : Addr) (hit : save.Contains p) : ¬ (keyOutput s.cpu).Contains p := fun h =>
    caller.stackOutput p ⟨regionSlice_inside _ _ _ workValid fits p hit, h⟩
  have saved (i : Fin 12) : copied.mem.read64 (copied.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.cpu.readReg64 (savedRegister i.val) := by
    rw [sp]
    calc
      _ = (enteredState s.cpu 96#64).mem.read64 (cleared.sp + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have idx : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
        have inside : save.Contains (cleared.sp + BitVec.ofNat 64 (8 * i.val + j.val)) := by
          rw [← saveBase]
          exact caller_region_contains_offset _ saveValid _ idx
        exact (keeps _ (saveOutside _ inside)).trans (ready.spill ⟨_, idx⟩)
      _ = _ := by
        rw [ready.stack]
        exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have aligned : copied.spAligned = true := by
    rw [show copied.spAligned = (copied.sp &&& 15#64 == 0#64) from rfl, sp, ready.stack]
    have low : 96 ≤ s.cpu.sp.toNat := by
      have lower : 96 ≤ profileKeyFrameBytes fast := by cases fast <;> decide
      exact lower.trans caller.available
    have masked : (s.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
      stack_mask _ (stackRegion_aligned _ 96 caller.aligned (by decide) low)
    rw [masked]
    rfl
  have frameRead (i : Fin 12) : copied.mem.canRead (copied.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp, ← saveBase]
    apply caller_region_read _ save saveValid
    · intro p hp
      have eq := keeps p (saveOutside p hp)
      have inWork := regionSlice_inside _ _ _ workValid fits p hp
      have ok := ready.grants.read p 1 (caller.stackRead p inWork).2
      simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using ok
    · have := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
  let out := restoreState copied 96#64
  have exitRun : runRange (armKey os fast) 0x78 7 copied = some out := by
    simpa only [runRange, short_return_decode] using (returns copied aligned frameRead).2.1
  have supported : rangeSupported (armKey os fast) 0x78 7 = true := by cases fast <;> cases os <;> decide +kernel
  obtain ⟨exit, exitLength⟩ := routine_range_observes pc (by decide) (motion.keeps_code ready.loaded)
    supported exitRun (show out.status = .Running from live)
  have fp := congrArg (fun q : Arm64.State => (q.vregs, q.fpsr, q.tpidrEl0)) nonMem
  have x18 : copied.readReg64 (.gpr 18#5) = cleared.readReg64 (.gpr 18#5) := congrFun nv ⟨0, by decide⟩
  have platform : keyPlatform copied = keyPlatform s.cpu :=
    (Prod.ext x18 fp).trans ready.platform
  have ret : out.pc = s.cpu.readReg64 .lr := saved ⟨1, by decide⟩
  refine ⟨⟨out, s.fpcr⟩, _, (first.append motion).append exit, ?_, ?_, ?_, ret, live, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_append, firstLength, bodyLength, exitLength]
    omega
  · have observed := restore_code_events copied 96#64 aligned frameRead
    have wordLink : copied.mem.read64 (copied.sp + 8#64) = s.cpu.readReg64 .lr := saved ⟨1, by decide⟩
    rw [wordLink, pc, sp, ready.stack] at observed
    have retTrace : rangeEvents (armKey os fast) 0x78 7 copied = acceleratedKeyReturnTrace keyBase s.cpu := by
      simpa only [rangeEvents, short_return_decode, key_return_decoded, Option.getD_some,
        acceleratedKeyReturnTrace] using observed
    change (_ ++ keyShortEvents imageBase cleared.sp (cleared.readReg64 .x0) (cleared.readReg64 .x1) input) ++ _ = _
    rw [firstTrace, ready.stack, ready.source, ready.dest, retTrace]
    rfl
  · change copied.sp + 96#64 = s.cpu.sp
    rw [sp, ready.stack, BitVec.sub_add_cancel]
  · simpa (config := { decide := true }) [out, restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x0, Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28] using status
  · have afterRestore : keyPlatform out = keyPlatform copied := by
      simp (config := { decide := true }) [keyPlatform, out, restoreState, restoreRegs, Arm64.State.readReg64,
        Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
        Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
        Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28]
    exact afterRestore.trans platform
  · intro i
    change out.readReg64 (savedRegister i.val) = _
    rw [show out = restoreState copied 96#64 from rfl, restored_register]
    exact saved i
  · intro i
    change copied.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = _
    rw [← ready.dest]
    have b := bytes i
    rw [getElem!_pos _ _ (by
      change i.val < (hmacKey input).toArray.size
      rw [(hmacKey input).size_toArray]
      exact i.isLt)] at b
    exact b
  · intro p offStack offOutput
    exact (keeps p offOutput).trans (ready.frame p offStack offOutput)

abbrev accelerated_key_short_first_return := profile_key_short_first_return true

end Crypto.HMACSHA256.ARM64
