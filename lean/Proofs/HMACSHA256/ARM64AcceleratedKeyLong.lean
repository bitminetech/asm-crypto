import Proofs.HMACSHA256.ARM64AcceleratedKeyPrelude

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

private theorem return_decode (os : System) :
    decodeRange (armKey os true) 0x78 7 = decodeRange key 0x78 7 := by
  cases os <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem accelerated_key_long_first_return (os : System) (keyBase : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : AcceleratedKeyCaller os keyBase s.cpu input extent authority) (long : 64 < input.bytes.size) :
    ∃ (tested shaStart : Arm64.State) (after out : Crypto.ARM64.CallFrame.State)
        (front suffix : List InstructionObservation) (hashed : List Crypto.ARM64.SHA.Event),
      RoutineLocalSteps (programAt (armKey os true) keyBase) s.cpu front tested ∧ front.length = 14 ∧
      front = acceleratedKeyLongPrefix keyBase s.cpu ∧
      tested.pc = keyBase + 0x74#64 ∧
      tested.sp = s.cpu.sp - 96#64 ∧ tested.readReg64 .x0 = s.cpu.readReg64 .x0 ∧
      tested.readReg64 .x1 = s.cpu.readReg64 .x1 ∧
      (programAt (armKey os true) keyBase).CodeLoaded tested.mem ∧
      shaStart = relocatedKeyCall os true keyBase tested ∧
      Crypto.ARM64.SHA.CallerEntry (relocatedKeyTarget os true keyBase) shaStart input extent authority ∧
      Arm64.Step (programAt (armKey os true) keyBase) tested shaStart ∧
      Crypto.ARM64.SHA.ObservedSteps (relocatedKeyTarget os true keyBase) shaStart after.cpu hashed true ∧
      after.cpu.status = .Running ∧
      Crypto.ARM64.SHA.runFramed (relocatedKeyTarget os true keyBase) hashed.length ⟨shaStart, s.fpcr⟩ =
        some (after, hashed) ∧
      RoutineLocalSteps (programAt (armKey os true) keyBase) after.cpu suffix out.cpu ∧ suffix.length = 7 ∧
      suffix = acceleratedKeyReturnTrace keyBase s.cpu ∧
      out.cpu.sp = s.cpu.sp ∧ out.cpu.pc = s.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
      out.cpu.readReg64 .x0 = 0 ∧ out.fpcr = s.fpcr ∧
      (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)) ∧
      out.cpu.readReg64 (.gpr 18#5) = s.cpu.readReg64 (.gpr 18#5) ∧
      Crypto.ARM64.SHA.PreservedVectors s.cpu out.cpu ∧
      out.cpu.fpsr = s.cpu.fpsr ∧ out.cpu.tpidrEl0 = s.cpu.tpidrEl0 ∧
      (∀ i : Fin 64, out.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) =
        (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, ¬ (acceleratedKeyFrame s.cpu).Contains p → ¬ (keyOutput s.cpu).Contains p →
        out.cpu.mem.cells p = s.cpu.mem.cells p) := by
  obtain ⟨tested, front, pre, preLength, preTrace, branch, loaded, stk, src, dst, entry, clear, clearSep,
    grants, platform, spill, preFrame⟩ := accelerated_key_prepare_long os keyBase s.cpu input extent authority caller long
  let shaStart := relocatedKeyCall os true keyBase tested
  obtain ⟨after, hashed, call, hashRun, observed, result, fpcr, ret, bytes⟩ :=
    accelerated_key_after_clear os keyBase ⟨tested, s.fpcr⟩ input extent authority branch long loaded
      entry (fun i _ => clear i) (fun i _ => clearSep i)
  let work := acceleratedKeyFrame s.cpu
  let lower := regionSlice work 0 128
  let upper := regionSlice work 128 96
  have workValid : work.Valid := stackRegion_valid _ _ caller.available
  have lowerFits : 0 + 128 ≤ work.bytes := by change 0 + 128 ≤ 224; decide
  have upperFits : 128 + 96 ≤ work.bytes := by change 128 + 96 ≤ 224; decide
  have lowerValid : lower.Valid := regionSlice_valid _ _ _ workValid lowerFits
  have upperValid : upper.Valid := regionSlice_valid _ _ _ workValid upperFits
  have inLower (p : Addr) (h : lower.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid lowerFits p h
  have inUpper (p : Addr) (h : upper.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid upperFits p h
  have upperBase : upper.base = tested.sp := by
    rw [stk]
    exact congrArg Region.base (stackRegion_slice s.cpu.sp 224 128 96 (by decide))
  have lowerBase : lower.base = Crypto.ARM64.SHA.stackBuffer shaStart := by
    change lower.base = tested.sp - 128#64
    rw [stk, BitVec.sub_sub]
    exact congrArg Region.base (stackRegion_slice s.cpu.sp 224 0 128 (by decide))
  have calleeDst : shaStart.readReg64 .x1 = s.cpu.readReg64 .x1 := by
    simpa (config := {decide := true}) [shaStart, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr,
      Arm64.Reg.x1] using dst
  have keeps (p : Addr) (offStack : ¬ lower.Contains p) (offOut : ¬ (keyOutput s.cpu).Contains p) :
      after.cpu.mem.cells p = tested.mem.cells p := by
    have outside := caller_outside_delta lower lowerValid p offStack
    rw [lowerBase] at outside
    have output := caller_outside_delta _ caller.outputValid p offOut
    change 64 ≤ (p - s.cpu.readReg64 .x1).toNat at output
    rw [← calleeDst] at output
    exact result.frame p outside (Nat.le_trans (by decide) output)
  have saveOK (p : Addr) (inside : upper.Contains p) : after.cpu.mem.cells p = tested.mem.cells p := by
    apply keeps p
    · intro overlapping
      exact regionSlices_disjoint work 0 128 128 96 workValid (by decide) upperFits p ⟨overlapping, inside⟩
    · intro overlapping
      exact caller.stackOutput p ⟨inUpper p inside, overlapping⟩
  have saved (i : Fin 12) : after.cpu.mem.read64 (after.cpu.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.cpu.readReg64 (savedRegister i.val) := by
    have sp : after.cpu.sp = tested.sp := result.stack
    rw [sp]
    calc
      _ = (enteredState s.cpu 96#64).mem.read64 (tested.sp + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have idx : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
        have hit : upper.Contains (tested.sp + BitVec.ofNat 64 (8 * i.val + j.val)) := by
          rw [← upperBase]
          exact caller_region_contains_offset _ upperValid _ idx
        exact (saveOK _ hit).trans (spill ⟨_, idx⟩)
      _ = _ := by
        rw [stk]
        exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have sp : after.cpu.sp = tested.sp := result.stack
  have aligned : after.cpu.spAligned = true := by
    rw [show after.cpu.spAligned = (after.cpu.sp &&& 15#64 == 0#64) from rfl, sp, stk]
    have low : 96 ≤ s.cpu.sp.toNat := by have available : 224 ≤ s.cpu.sp.toNat := caller.available; omega
    have masked : (s.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
      stack_mask _ (stackRegion_aligned _ 96 caller.aligned (by decide) low)
    rw [masked]
    rfl
  have readable (i : Fin 12) : after.cpu.mem.canRead (after.cpu.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [sp, ← upperBase]
    apply caller_region_read _ upper upperValid
    · intro p hp
      have eq := saveOK p hp
      have ok := grants.read p 1 (caller.stackRead p (inUpper p hp)).2
      simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using ok
    · have := i.isLt
      change 8 * i.val + 8 ≤ 96
      omega
  have code : (programAt (armKey os true) keyBase).CodeLoaded after.cpu.mem := by
    obtain ⟨align, bound, actual⟩ := codeLoaded_iff.mp loaded
    apply codeLoaded_iff.mpr
    refine ⟨align, bound, ?_⟩
    intro j hj
    have hit : (acceleratedKeyText os keyBase).Contains (keyBase + BitVec.ofNat 64 j) := by
      apply caller_region_contains_offset _ caller.keyValid
      simpa only [programAt, List.length_map, Array.length_toList] using hj
    have eq := keeps _
      (fun near => caller.stackKey _ ⟨inLower _ near, hit⟩)
      (fun near => caller.outputKey _ ⟨near, hit⟩)
    have point := actual j hj
    change after.cpu.mem.read8 (keyBase + BitVec.ofNat 64 j) = _ ∧
      after.cpu.mem.perm (keyBase + BitVec.ofNat 64 j) = _ ∧
      after.cpu.mem.isLazyFree (keyBase + BitVec.ofNat 64 j) = _
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using point
  let out := restoreState after.cpu 96#64
  have epilogue : runRange (armKey os true) 0x78 7 after.cpu = some out := by
    simpa only [runRange, return_decode] using (returns after.cpu aligned readable).2.1
  have supported : rangeSupported (armKey os true) 0x78 7 = true := by cases os <;> decide +kernel
  obtain ⟨restored, restLength⟩ := routine_range_observes ret (by decide) code supported epilogue
    (show out.status = .Running from result.live)
  have returnAddress : out.pc = s.cpu.readReg64 .lr := saved ⟨1, by decide⟩
  have platformBefore : keyPlatform shaStart = keyPlatform s.cpu := by
    simpa (config := {decide := true}) [shaStart, relocatedKeyCall, keyPlatform,
      Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr] using platform
  have resultX18 : after.cpu.readReg64 (.gpr 18#5) = shaStart.readReg64 (.gpr 18#5) :=
    congrFun result.saved ⟨0, by decide⟩
  have platformAfter : keyPlatform out = keyPlatform after.cpu := by
    simp (config := {decide := true}) [keyPlatform, out, restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
      Arm64.Reg.x28]
  refine ⟨tested, shaStart, after, ⟨out, after.fpcr⟩, front, _, hashed, pre, preLength, preTrace, branch, stk, src, dst, loaded, rfl, entry, call, observed, result.live, hashRun,
    restored, restLength, ?_, ?_, returnAddress, result.live, ?_, fpcr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have observe := restore_code_events after.cpu 96#64 aligned readable
    have wordLink : after.cpu.mem.read64 (after.cpu.sp + 8#64) = s.cpu.readReg64 .lr := saved ⟨1, by decide⟩
    rw [wordLink, ret, sp, stk] at observe
    simpa only [rangeEvents, return_decode, key_return_decoded, Option.getD_some, acceleratedKeyReturnTrace] using observe
  · change after.cpu.sp + 96#64 = s.cpu.sp
    rw [sp, stk, BitVec.sub_add_cancel]
  · simpa (config := {decide := true}) [out, restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x0, Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28] using result.status
  · intro i
    change out.readReg64 (savedRegister i.val) = _
    rw [show out = restoreState after.cpu 96#64 from rfl, restored_register]
    exact saved i
  · exact (congrArg Prod.fst platformAfter).trans (resultX18.trans (congrArg Prod.fst platformBefore))
  · intro r lo hi
    have vecBefore := congrArg (fun p => p.2.1) platformBefore
    have vecAfter := congrArg (fun p => p.2.1) platformAfter
    calc
      out.readVReg128 r = after.cpu.readVReg128 r := congrArg (fun vf => vf.read r) vecAfter
      _ = shaStart.readVReg128 r := result.vectors r lo hi
      _ = s.cpu.readVReg128 r := congrArg (fun vf => vf.read r) vecBefore
  · exact (congrArg (fun p => p.2.2.1) platformAfter).trans
      (result.fpStatus.trans (congrArg (fun p => p.2.2.1) platformBefore))
  · exact (congrArg (fun p => p.2.2.2) platformAfter).trans
      (result.threadPointer.trans (congrArg (fun p => p.2.2.2) platformBefore))
  · intro i
    change after.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = _
    rw [← dst]
    exact bytes i
  · intro p offStack offOut
    exact (keeps p (fun hit => offStack (inLower _ hit)) offOut).trans (preFrame p offStack offOut)

end Crypto.HMACSHA256.ARM64
