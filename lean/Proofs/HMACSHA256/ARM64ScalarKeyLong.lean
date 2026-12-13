import Proofs.HMACSHA256.ARM64ScalarKeyEnterSHA

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open KeyProfile

private theorem return_decode (os : System) :
    decodeRange (armKey os false) 0x78 7 = decodeRange key 0x78 7 := by
  cases os <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem scalar_key_long_first_return (os : System) (keyBase : Addr)
    (s : Crypto.ARM64.CallFrame.State) (input : ByteList) (extent : Nat) (authority : Authority)
    (caller : ProfileKeyCaller false os keyBase s.cpu input extent authority) (long : 64 < input.bytes.size) :
    ∃ (tested shaStart : Arm64.State) (after out : Crypto.ARM64.CallFrame.State)
        (front suffix : List InstructionObservation) (hashed : List InstructionObservation),
      RoutineLocalSteps (programAt (armKey os false) keyBase) s.cpu front tested ∧ front.length = 14 ∧
      front = acceleratedKeyLongPrefix keyBase s.cpu ∧
      tested.pc = keyBase + 0x74#64 ∧
      tested.sp = s.cpu.sp - 96#64 ∧ tested.readReg64 .x0 = s.cpu.readReg64 .x0 ∧
      tested.readReg64 .x1 = s.cpu.readReg64 .x1 ∧
      (programAt (armKey os false) keyBase).CodeLoaded tested.mem ∧
      shaStart = relocatedKeyCall os false keyBase tested ∧
      CallerEntry (relocatedKeyTarget os false keyBase) shaStart input extent ∧
      RoutineLocalSteps (programAt (armKey os false) keyBase) tested
        [profileKeyBLTrace false os keyBase tested.sp] shaStart ∧
      ShaCallResult (relocatedKeyTarget os false keyBase) shaStart after.cpu input hashed ∧
      Crypto.ARM64.CallFrame.FramedReturn (relocatedKeyTarget os false keyBase)
        (512 + 4000 * ((input.bytes.size + 8) / 64 + 1)) ⟨shaStart, s.fpcr⟩ after ∧
      RoutineLocalSteps (programAt (armKey os false) keyBase) after.cpu suffix out.cpu ∧ suffix.length = 7 ∧
      suffix = acceleratedKeyReturnTrace keyBase s.cpu ∧
      out.cpu.sp = s.cpu.sp ∧ out.cpu.pc = s.cpu.readReg64 .lr ∧ out.cpu.status = .Running ∧
      out.cpu.readReg64 .x0 = 0 ∧ out.fpcr = s.fpcr ∧
      (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = s.cpu.readReg64 (savedRegister i.val)) ∧
      out.cpu.readReg64 (.gpr 18#5) = s.cpu.readReg64 (.gpr 18#5) ∧
      out.cpu.vregs = s.cpu.vregs ∧
      out.cpu.fpsr = s.cpu.fpsr ∧ out.cpu.tpidrEl0 = s.cpu.tpidrEl0 ∧
      (∀ i : Fin 64, out.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) =
        (hmacKey input)[i.val].toBitVec) ∧
      (∀ p, ¬ (profileKeyFrame false s.cpu).Contains p → ¬ (keyOutput s.cpu).Contains p →
        out.cpu.mem.cells p = s.cpu.mem.cells p) := by
  obtain ⟨tested, front, pre, preLength, preTrace, branch, loaded, stk, src, dst, entry, clear, clearSep,
    grants, platform, spill, preFrame⟩ := scalar_key_prepare_long os keyBase s.cpu input extent authority caller long
  let shaStart := relocatedKeyCall os false keyBase tested
  let target := relocatedKeyTarget os false keyBase
  have call := profile_key_bl_local false os keyBase tested branch (show tested.status = .Running from entry.running) loaded
  obtain ⟨cpuAfter, hashed, result⟩ := sha_actual_call entry
  let after : Crypto.ARM64.CallFrame.State := ⟨cpuAfter, s.fpcr⟩
  obtain ⟨framedOut, framed, _, sameFPCR, _, _, _, _⟩ :=
    sha256_framed target shaStart input.bytes s.fpcr (caller_entry_inputs _ _ _ _ entry)
  have sameCPU : framedOut.cpu = cpuAfter := Option.some.inj (framed.native_result.symm.trans result.returned)
  have sameFramed : framedOut = after := by
    cases framedOut with
    | mk cpu control =>
      change cpu = cpuAfter at sameCPU
      change control = s.fpcr at sameFPCR
      simp [after, sameCPU, sameFPCR]
  rw [sameFramed] at framed
  have ret : after.cpu.pc = keyBase + 0x78#64 := by
    change cpuAfter.pc = _
    rw [result.returnAddress]
    change (relocatedKeyCall os false keyBase tested).readReg64 .lr = _
    rw [show (relocatedKeyCall os false keyBase tested).readReg64 .lr = tested.pc + 4#64 from by
      simp [relocatedKeyCall, Arm64.Reg.lr]]
    rw [branch, BitVec.add_assoc]
    rfl
  have bytes (i : Fin 64) : after.cpu.mem.read8 (tested.readReg64 .x1 + BitVec.ofNat 64 i.val) =
      (EthLib.Base.packBytes (hmacKey input))[i.val]!.toBitVec := by
    have sameDst : shaStart.readReg64 .x1 = tested.readReg64 .x1 := by
      simp (config := {decide := true}) [shaStart, relocatedKeyCall, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x1]
    rw [hmacKey_long_byte input long caller.lengthBound]
    by_cases first : i.val < 32
    · rw [if_pos first]
      let j : Fin 32 := ⟨i.val, first⟩
      have value := congrArg (fun digest : Vector (BitVec 8) 32 => digest[j.val]) result.digest
      have bound : j.val < (EthLib.Base.packBytes (sha256 input).2).size := by
        change j.val < (sha256 input).2.toArray.size
        rw [Vector.size_toArray]
        exact j.isLt
      rw [getElem!_pos (EthLib.Base.packBytes (sha256 input).2) i.val bound, ← sameDst]
      simpa only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] using value
    · rw [if_neg first]
      have delta : 32 ≤ (tested.readReg64 .x1 + BitVec.ofNat 64 i.val - shaStart.readReg64 .x1).toNat := by
        rw [sameDst, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
        omega
      have same := result.frame _ (clearSep i) delta
      change _ = tested.mem.cells _ at same
      change cpuAfter.mem.read8 _ = _
      simp only [Arm64.Memory.read8, same]
      exact clear i
  let work := profileKeyFrame false s.cpu
  let lower := regionSlice work 0 416
  let upper := regionSlice work 416 96
  have workValid : work.Valid := stackRegion_valid _ _ caller.available
  have lowerFits : 0 + 416 ≤ work.bytes := by change 0 + 416 ≤ 512; decide
  have upperFits : 416 + 96 ≤ work.bytes := by change 416 + 96 ≤ 512; decide
  have lowerValid : lower.Valid := regionSlice_valid _ _ _ workValid lowerFits
  have upperValid : upper.Valid := regionSlice_valid _ _ _ workValid upperFits
  have inLower (p : Addr) (h : lower.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid lowerFits p h
  have inUpper (p : Addr) (h : upper.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid upperFits p h
  have upperBase : upper.base = tested.sp := by
    rw [stk]
    exact congrArg Region.base (stackRegion_slice s.cpu.sp 512 416 96 (by decide))
  have lowerBase : lower.base = entryStack shaStart := by
    change lower.base = tested.sp - 416#64
    rw [stk, BitVec.sub_sub]
    exact congrArg Region.base (stackRegion_slice s.cpu.sp 512 0 416 (by decide))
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
      exact regionSlices_disjoint work 0 416 416 96 workValid (by decide) upperFits p ⟨overlapping, inside⟩
    · intro overlapping
      exact caller.stackOutput p ⟨inUpper p inside, overlapping⟩
  have saved (i : Fin 12) : after.cpu.mem.read64 (after.cpu.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.cpu.readReg64 (savedRegister i.val) := by
    have sp : after.cpu.sp = tested.sp := result.abi.stack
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
  have sp : after.cpu.sp = tested.sp := result.abi.stack
  have aligned : after.cpu.spAligned = true := by
    rw [show after.cpu.spAligned = (after.cpu.sp &&& 15#64 == 0#64) from rfl, sp, stk]
    have low : 96 ≤ s.cpu.sp.toNat := by have available : 512 ≤ s.cpu.sp.toNat := caller.available; omega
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
  have code : (programAt (armKey os false) keyBase).CodeLoaded after.cpu.mem := by
    obtain ⟨align, bound, actual⟩ := codeLoaded_iff.mp loaded
    apply codeLoaded_iff.mpr
    refine ⟨align, bound, ?_⟩
    intro j hj
    have hit : (profileKeyText false os keyBase).Contains (keyBase + BitVec.ofNat 64 j) := by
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
  have epilogue : runRange (armKey os false) 0x78 7 after.cpu = some out := by
    simpa only [runRange, return_decode] using (returns after.cpu aligned readable).2.1
  have supported : rangeSupported (armKey os false) 0x78 7 = true := by cases os <;> decide +kernel
  obtain ⟨restored, restLength⟩ := routine_range_observes ret (by decide) code supported epilogue
    (show out.status = .Running from result.running)
  have returnAddress : out.pc = s.cpu.readReg64 .lr := saved ⟨1, by decide⟩
  have platformBefore : keyPlatform shaStart = keyPlatform s.cpu := by
    simpa (config := {decide := true}) [shaStart, relocatedKeyCall, keyPlatform,
      Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.lr] using platform
  have resultX18 : after.cpu.readReg64 (.gpr 18#5) = shaStart.readReg64 (.gpr 18#5) :=
    result.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)
  have platformAfter : keyPlatform out = keyPlatform after.cpu := by
    simp (config := {decide := true}) [keyPlatform, out, restoreState, restoreRegs, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.sp, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25, Arm64.Reg.x26, Arm64.Reg.x27,
      Arm64.Reg.x28]
  refine ⟨tested, shaStart, after, ⟨out, after.fpcr⟩, front, _, hashed, pre, preLength, preTrace, branch, stk, src, dst, loaded, rfl, entry, call, result, framed,
    restored, restLength, ?_, ?_, returnAddress, result.running, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact (congrArg (fun p => p.2.1) platformAfter).trans
      (result.abi.vectors.trans (congrArg (fun p => p.2.1) platformBefore))
  · exact (congrArg (fun p => p.2.2.1) platformAfter).trans
      (result.abi.fpsr.trans (congrArg (fun p => p.2.2.1) platformBefore))
  · exact (congrArg (fun p => p.2.2.2) platformAfter).trans
      (result.abi.threadPointer.trans (congrArg (fun p => p.2.2.2) platformBefore))
  · intro i
    change after.cpu.mem.read8 (s.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = _
    rw [← dst]
    have packed := getElem!_pos (EthLib.Base.packBytes (hmacKey input)) i.val (by
      change i.val < (hmacKey input).toArray.size
      rw [Vector.size_toArray]
      exact i.isLt)
    simpa only [packed] using bytes i
  · intro p offStack offOut
    exact (keeps p (fun hit => offStack (inLower _ hit)) offOut).trans (preFrame p offStack offOut)

end Crypto.HMACSHA256.ARM64
