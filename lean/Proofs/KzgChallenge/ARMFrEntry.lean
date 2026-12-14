import Proofs.KzgChallenge.ARMHashPath
import Proofs.KzgChallenge.ARMMemory

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (locals codeRegion inputRegion outputRegion radixRegion
  multiplyRegion constantsRegion)

def frEntry (image : Image) (base : Word) (hashed : State) : State :=
  called image base .digest (argumentState hashed .x19)

theorem mode_mask (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (p &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem fr_entry_regs {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed : State} {headTrace sha : List InstructionObservation}
    (run : HashPath c outBlob hashed headTrace sha) :
    (frEntry image base hashed).readReg64 .x1 = c.cpu.readReg64 .x3 ∧
    (frEntry image base hashed).readReg64 .x0 = (scratchData c.cpu) + 131200#64 ∧
    (frEntry image base hashed).sp = c.cpu.sp - 96#64 ∧
      (frEntry image base hashed).status = .Running := by
  have g := hash_entry_regs c outBlob run.copy
  have first : hashed.readReg64 .x19 = (hashEntry image base outBlob).readReg64 .x19 :=
    congrFun run.result.abi.nonvolatile ⟨1, by decide⟩
  have work : hashed.readReg64 .x22 = (hashEntry image base outBlob).readReg64 .x22 :=
    congrFun run.result.abi.nonvolatile ⟨4, by decide⟩
  exact ⟨first.trans g.2.2.1, congrArg (· + 131200#64) (work.trans g.2.2.2.1),
    run.result.abi.stack.trans g.2.2.2.2.1, run.result.running⟩

theorem fr_stack {image : Image} {base : Word} {c : Invocation image base}
    {outBlob hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c outBlob hashed wrapper sha) :
    Crypto.Kzg.FrFromDigest.ARM64.stackRegion (frEntry image base hashed) =
      regionSlice (frame c.cpu) 288 128 := by
  unfold Crypto.Kzg.FrFromDigest.ARM64.stackRegion locals regionSlice frame stackRegion
  rw [(fr_entry_regs run).2.2.1]
  congr 1
  bv_omega

theorem sha_frame_bytes {image : Image} {base : Word}
    {c : Invocation image base} {outBlob hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c outBlob hashed wrapper sha)
    (p : Word) (outside : ¬(scope image base c.cpu).exclusive p) :
    hashed.mem.cells p = c.cpu.mem.cells p :=
  by
    have stackIn : frame c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have workIn : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
    have stackAway : ¬(Accelerated.nested c.cpu.sp).Contains p := fun hit => outside ⟨_, stackIn,
      regionSlice_inside _ _ _ (c.exclusive_valid stackIn) (by change _ ≤ 512; decide) _ hit⟩
    have digestAway : ¬(hashOutput (scratchData c.cpu)).Contains p := fun hit => outside ⟨_, workIn,
      regionSlice_inside _ _ _ (c.exclusive_valid workIn) (by change _ ≤ 131232; decide) _ hit⟩
    exact (run.result.frame p stackAway digestAway).trans
      (linked_frame run.prepare c.authority p outside (hash_entry_regs c outBlob run.copy).2.2.2.2.2.2)

theorem HashPath.loaded {image : Image} {base : Word}
    {c : Invocation image base} {outBlob hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c outBlob hashed wrapper sha) (r : Routine) :
    (text image base r).CodeLoaded hashed.mem := by
  obtain ⟨align, fits, bytes⟩ := codeLoaded_iff.mp (c.load r)
  apply codeLoaded_iff.mpr
  refine ⟨align, fits, ?_⟩
  intro j hj
  have inside (a : Region) (mem : a ∈ sharedRegions image base c.cpu) (fit : j < a.bytes) :
      ¬(scope image base c.cpu).exclusive (a.base + BitVec.ofNat 64 j) := by
    rintro ⟨w, member, hit⟩
    exact c.borrow w member a mem _ ⟨hit, caller_region_contains_offset a (c.shared_valid mem) j fit⟩
  have away : ¬(scope image base c.cpu).exclusive ((text image base r).base + BitVec.ofNat 64 j) := by
    cases r with
    | wrapper =>
      apply inside ⟨base, 232⟩ (by simp [sharedRegions])
      have size : (text image base .wrapper).code.length = 232 := by
        change (codeAt image.linked 0#64).code.length = _
        cases image <;> decide +kernel
      rw [size] at hj
      exact hj
    | hash =>
      have a := inside (hashRegion image base) (by simp [sharedRegions])
      cases speed : image.fast <;> simp only [text, hashRegion, speed, Bool.false_eq_true, if_false, if_true] at a hj ⊢
      all_goals exact a hj
    | digest => exact inside (codeRegion (address image base .digest)) (by simp [sharedRegions]) hj
    | multiply => exact inside (multiplyRegion (address image base .digest)) (by simp [sharedRegions]) hj
  have cell := sha_frame_bytes run _ away
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj

private theorem cons_read64 {image : Image} {base : Word}
    {c : Invocation image base} {outBlob hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c outBlob hashed wrapper sha) {r : Region}
    (member : r ∈ sharedRegions image base c.cpu) (off : Nat) (inside : off + 8 ≤ r.bytes) :
    hashed.mem.read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply sha_frame_bytes run
  rintro ⟨mutable, m, writes⟩
  exact c.borrow mutable m r member _ ⟨writes,
    caller_region_contains_offset _ (c.shared_valid member) _ (by have := i.isLt; omega)⟩

private theorem aligned_add8 (a b : Word) (h : a.toNat % 8 = 0)
    (k : b.toNat % 8 = 0) : (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  omega

set_option maxHeartbeats 6000000 in
theorem fr_entry_ready {image : Image} {base : Word} (c : Invocation image base)
    {outBlob hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c outBlob hashed wrapper sha) :
    Digest.Passing (address image base .digest) (frEntry image base hashed) := by
  let d := address image base .digest
  let s := frEntry image base hashed
  let st := Crypto.Kzg.FrFromDigest.ARM64.stackRegion s
  have g := fr_entry_regs run
  have stEq : st = regionSlice (frame c.cpu) 288 128 := fr_stack run
  have inEq : inputRegion s = hashOutput ((scratchData c.cpu)) :=
    congrArg (fun p : Word => (⟨p, 32⟩ : Region)) g.2.1
  have outEq : outputRegion s = resultRegion c.cpu :=
    congrArg (fun p : Word => (⟨p, 32⟩ : Region)) g.1
  have shCode : codeRegion d ∈ sharedRegions image base c.cpu := by simp [d, sharedRegions]
  have shMul : multiplyRegion d ∈ sharedRegions image base c.cpu := by simp [d, sharedRegions]
  have shRadix : radixRegion d ∈ sharedRegions image base c.cpu := by simp [d, sharedRegions]
  have shConst : constantsRegion d ∈ sharedRegions image base c.cpu := by simp [d, sharedRegions]
  have workIn : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have resultIn : resultRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have frameIn : frame c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have subSt : ∀ p, st.Contains p → (frame c.cpu).Contains p := by
    intro p atSt
    rw [stEq] at atSt
    exact regionSlice_inside _ _ _ (c.exclusive_valid frameIn) (by change _ ≤ 512; decide) _ atSt
  have subIn : ∀ p, (inputRegion s).Contains p → (workRegion c.cpu).Contains p := by
    intro p atIn
    rw [inEq] at atIn
    exact regionSlice_inside _ _ _ (c.exclusive_valid workIn) (by change _ ≤ 131232; decide) _ atIn
  have subOut : ∀ p, (outputRegion s).Contains p → (resultRegion c.cpu).Contains p := by
    rw [outEq]
    intro p hit
    exact hit
  have keepRead (p : Word) (h : (scope image base c.cpu).protected p) : s.mem.canRead p 1 = true :=
    run.result.readable p h
  have keepWrite (p : Word) (h : (scope image base c.cpu).exclusive p) : s.mem.canWrite p 1 = true := by
    exact run.result.write p h
  have sp : s.sp.toNat % 16 = 0 := by
    rw [g.2.2.1]
    exact Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide)
      (by have := c.stackAvailable; omega)
  have enough : 128 ≤ s.sp.toNat := by
    rw [g.2.2.1]
    have room := Crypto.HMACSHA256.frame_base_end c.cpu.sp 96 (by have := c.stackAvailable; omega)
    have := c.stackAvailable
    omega
  have base8 : base.toNat % 8 = 0 := by have := c.baseAligned; omega
  have returnAlign : (base + 196#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
    have := c.baseAligned
    change (base.toNat + 196) % 4 = 0
    omega
  have constWord (off : Nat) (fit : off + 8 ≤ 40) :
      s.mem.read64 ((constantsRegion d).base + BitVec.ofNat 64 off) =
        c.cpu.mem.read64 ((constantsRegion d).base + BitVec.ofNat 64 off) :=
    cons_read64 run shConst off fit
  have radixWord (off : Nat) (fit : off + 8 ≤ 32) :
      s.mem.read64 ((radixRegion d).base + BitVec.ofNat 64 off) =
        c.cpu.mem.read64 ((radixRegion d).base + BitVec.ofNat 64 off) :=
    cons_read64 run shRadix off fit
  refine {
    live := g.2.2.2
    pc := rfl
    image := run.loaded .digest
    multiplyImage := run.loaded .multiply
    stackAligned := by
      change (s.sp &&& 15#64 == 0#64) = true
      rw [mode_mask _ sp]
      decide
    savedAligned := mode_mask _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 96 sp (by decide) (by omega))
    localAligned := mode_mask _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 128 sp (by decide) enough)
    returnAligned := returnAlign
    radixAligned := ?_
    outputAligned := by rw [outEq]; exact c.aligned _ (by simp)
    constantAligned := ?_
    codeValid := c.shared_valid shCode
    stackValid := by
      change st.Valid
      rw [stEq]
      exact regionSlice_valid _ _ _ (c.exclusive_valid frameIn) (by change _ ≤ 512; decide)
    inputValid := by rw [inEq]; exact regionSlice_valid _ _ _ (c.exclusive_valid workIn) (by change _ ≤ 131232; decide)
    radixValid := c.shared_valid shRadix
    outputValid := by rw [outEq]; exact c.exclusive_valid resultIn
    multiplyValid := c.shared_valid shMul
    constantsValid := c.shared_valid shConst
    stackInput := disjoint_subsets c.frameWork subSt subIn
    outputInput := disjoint_subsets c.resultWork subOut subIn
    stackRadix := disjoint_subsets (c.borrow _ frameIn _ shRadix) subSt (fun _ h => h)
    stackOutput := disjoint_subsets c.frameResult subSt subOut
    stackCode := disjoint_subsets (c.borrow _ frameIn _ shCode) subSt (fun _ h => h)
    stackMultiply := disjoint_subsets (c.borrow _ frameIn _ shMul) subSt (fun _ h => h)
    stackConstants := disjoint_subsets (c.borrow _ frameIn _ shConst) subSt (fun _ h => h)
    outputCode := disjoint_subsets (c.borrow _ resultIn _ shCode) subOut (fun _ h => h)
    outputMultiply := disjoint_subsets (c.borrow _ resultIn _ shMul) subOut (fun _ h => h)
    outputConstants := disjoint_subsets (c.borrow _ resultIn _ shConst) subOut (fun _ h => h)
    outputRadix := disjoint_subsets (c.borrow _ resultIn _ shRadix) subOut (fun _ h => h)
    readInput := fun p h => keepRead p (.inr ⟨_, workIn, subIn p h⟩)
    readRadix := fun p h => keepRead p (.inl ⟨_, shRadix, h⟩)
    readConstants := fun p h => keepRead p (.inl ⟨_, shConst, h⟩)
    readStack := fun p h => keepRead p (.inr ⟨_, frameIn, subSt p h⟩)
    writeStack := fun p h => keepWrite p ⟨_, frameIn, subSt p h⟩
    writeOutput := fun p h => keepWrite p ⟨_, resultIn, subOut p h⟩
    radixMatch := ?_
    constantsMatch := ?_
    inverseMatch := (constWord 32 (by decide)).trans c.inverse
  }
  · change (d + BitVec.ofNat 64 Crypto.Kzg.FrFromDigest.arm64R2Offset).toNat % 8 = 0
    apply aligned_add8 _ _ _ (by decide +kernel)
    exact aligned_add8 _ _ base8 (by cases image <;> decide +kernel)
  · change (Crypto.Kzg.FrFromDigest.ARM64.multiplyBase d + BitVec.ofNat 64
        Crypto.Kzg.FrMul.arm64ModulusOffset).toNat % 8 = 0
    apply aligned_add8 _ _ _ (by decide +kernel)
    apply aligned_add8 _ _ _ (by decide +kernel)
    exact aligned_add8 _ _ base8 (by cases image <;> decide +kernel)
  · have words : readLimbs s.mem (radixRegion d).base = readLimbs c.cpu.mem (radixRegion d).base := by
      simp only [readLimbs, radixWord 8 (by decide), radixWord 16 (by decide), radixWord 24 (by decide)]
      have low : s.mem.read64 (radixRegion d).base = c.cpu.mem.read64 (radixRegion d).base := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using radixWord 0 (by decide)
      rw [low]
    rw [words]
    exact c.radix
  · have words : readLimbs s.mem (constantsRegion d).base = readLimbs c.cpu.mem (constantsRegion d).base := by
      simp only [readLimbs, constWord 8 (by decide), constWord 16 (by decide), constWord 24 (by decide)]
      have low : s.mem.read64 (constantsRegion d).base = c.cpu.mem.read64 (constantsRegion d).base := by
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using constWord 0 (by decide)
      rw [low]
    rw [words]
    exact c.modulus

end Crypto.Kzg.Challenge.ARM64
