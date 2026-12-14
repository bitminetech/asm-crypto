import Proofs.KzgCellChallenge.ARMHashPath
import Proofs.KzgChallenge.ARMDigest
import Proofs.KzgChallenge.ARMMemory

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Kzg.Challenge.ARM64 (linked_readable linked_frame)
open Crypto.Kzg.Challenge.ARM64.Digest (Passing)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets stackRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (locals codeRegion inputRegion outputRegion radixRegion
  multiplyRegion constantsRegion)

def frEntry (image : Image) (base : Word) (hashed : State) : State :=
  CallSite.digest.entry image base hashed

theorem mode_mask (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (p &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

private def resultRegion (s : State) : Region := ⟨s.readReg64 .x0, 32⟩

theorem fr_stack {image : Image} {base : Word} {c : Invocation image base}
    {before hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c before hashed wrapper sha) :
    Crypto.Kzg.FrFromDigest.ARM64.stackRegion (frEntry image base hashed) =
      regionSlice (frame c.cpu) 288 128 := by
  unfold Crypto.Kzg.FrFromDigest.ARM64.stackRegion locals regionSlice frame stackRegion
  rw [show (frEntry image base hashed).sp = _ from run.digest_arguments.2.2.1]
  congr 1
  bv_omega

private theorem const_read64 {image : Image} {base : Word}
    {c : Invocation image base} {before hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c before hashed wrapper sha) {r : Region}
    (member : r ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2))) (off : Nat) (inside : off + 8 ≤ r.bytes) :
    hashed.mem.read64 (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine (run.unchanged _ ?_).trans
    (framed_shared c _ ⟨r, member, caller_region_contains_offset _
      (c.geometry.valid _ (List.mem_append_left _ member)) _
      (by have := i.isLt; omega)⟩)
  rintro ⟨mutable, m, writes⟩
  exact c.geometry.readWrite mutable m r member _ ⟨writes,
    caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ member)) _
      (by have := i.isLt; omega)⟩

private theorem aligned_add8 (a b : Word) (h : a.toNat % 8 = 0)
    (k : b.toNat % 8 = 0) : (a + b).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  omega

set_option maxHeartbeats 6000000 in
theorem fr_entry_ready {image : Image} {base : Word} (c : Invocation image base)
    {before hashed : State} {wrapper sha : List InstructionObservation}
    (run : HashPath c before hashed wrapper sha) :
    Passing (digestBase image base) (frEntry image base hashed) := by
  let d := digestBase image base
  let s := frEntry image base hashed
  let st := Crypto.Kzg.FrFromDigest.ARM64.stackRegion s
  have g := run.digest_arguments
  have stEq : st = regionSlice (frame c.cpu) 288 128 := fr_stack run
  have inEq : inputRegion s = c.args.digest (c.cpu.readReg64 .x2) :=
    congrArg (fun p : Word => (⟨p, 32⟩ : Region)) g.2.1
  have outEq : outputRegion s = resultRegion c.cpu :=
    congrArg (fun p : Word => (⟨p, 32⟩ : Region)) g.1
  have shCode : codeRegion d ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [d, shared, codeRegions]
  have shMul : multiplyRegion d ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [d, shared, codeRegions]
  have shRadix : radixRegion d ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [d, shared, codeRegions]
  have shConst : constantsRegion d ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [d, shared, codeRegions]
  have workIn : c.args.work (c.cpu.readReg64 .x2) ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [exclusive, resultRegion]
  have resultIn : resultRegion c.cpu ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [exclusive, resultRegion]
  have frameIn : frame c.cpu ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [exclusive, resultRegion]
  have subSt : ∀ p, st.Contains p → (frame c.cpu).Contains p := by
    intro p atSt
    rw [stEq] at atSt
    exact regionSlice_inside _ _ _ (c.geometry.valid _ (List.mem_append_right _ frameIn)) (by change _ ≤ 512; decide) _ atSt
  have subIn : ∀ p, (inputRegion s).Contains p → (c.args.work (c.cpu.readReg64 .x2)).Contains p := by
    intro p atIn
    rw [inEq] at atIn
    exact digest_inside (work_valid c) _ atIn
  have subOut : ∀ p, (outputRegion s).Contains p → (resultRegion c.cpu).Contains p := by
    rw [outEq]
    intro p hit
    exact hit
  have keepRead (p : Word) (h : (c.scope).protected p) : s.mem.canRead p 1 = true :=
    run.call.readable p h
  have keepWrite (p : Word) (h : c.scope.exclusive p) : s.mem.canWrite p 1 = true :=
    run.call.write p h
  have sp : s.sp.toNat % 16 = 0 := by
    rw [show s.sp = _ from g.2.2.1]
    exact Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 96 c.stackAligned (by decide)
      (by have := c.stackAvailable; omega)
  have enough : 128 ≤ s.sp.toNat := by
    rw [show s.sp = _ from g.2.2.1]
    have room := Crypto.HMACSHA256.frame_base_end c.cpu.sp 96 (by have := c.stackAvailable; omega)
    have := c.stackAvailable
    omega
  have base8 : base.toNat % 8 = 0 := by have := c.baseAligned; omega
  have returnAlign : (base + 320#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64)]
    have := c.baseAligned
    change (base.toNat + 320) % 4 = 0
    omega
  have constWord (off : Nat) (fit : off + 8 ≤ 40) :
      s.mem.read64 ((constantsRegion d).base + BitVec.ofNat 64 off) =
        c.cpu.mem.read64 ((constantsRegion d).base + BitVec.ofNat 64 off) :=
    const_read64 run shConst off fit
  have radixWord (off : Nat) (fit : off + 8 ≤ 32) :
      s.mem.read64 ((radixRegion d).base + BitVec.ofNat 64 off) =
        c.cpu.mem.read64 ((radixRegion d).base + BitVec.ofNat 64 off) :=
    const_read64 run shRadix off fit
  refine {
    live := g.2.2.2
    pc := rfl
    image := run.loaded .digest (by intro h; cases h) (by intro h; cases h)
    multiplyImage := run.loaded .multiply (by intro h; cases h) (by intro h; cases h)
    stackAligned := by
      change (s.sp &&& 15#64 == 0#64) = true
      rw [mode_mask _ sp]
      decide
    savedAligned := mode_mask _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 96 sp (by decide) (by omega))
    localAligned := mode_mask _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 128 sp (by decide) enough)
    returnAligned := returnAlign
    radixAligned := ?_
    outputAligned := by rw [outEq]; exact c.geometry.aligned _ (List.mem_append_right _ resultIn)
    constantAligned := ?_
    codeValid := c.geometry.valid _ (List.mem_append_left _ shCode)
    stackValid := by
      change st.Valid
      rw [stEq]
      exact regionSlice_valid _ _ _ (c.geometry.valid _ (List.mem_append_right _ frameIn)) (by change _ ≤ 512; decide)
    inputValid := by rw [inEq]; exact digest_valid (work_valid c)
    radixValid := c.geometry.valid _ (List.mem_append_left _ shRadix)
    outputValid := by rw [outEq]; exact c.geometry.valid _ (List.mem_append_right _ resultIn)
    multiplyValid := c.geometry.valid _ (List.mem_append_left _ shMul)
    constantsValid := c.geometry.valid _ (List.mem_append_left _ shConst)
    stackInput := disjoint_subsets (fun p hit => c.geometry.workStack p hit.symm) subSt subIn
    outputInput := disjoint_subsets c.geometry.resultWork subOut subIn
    stackRadix := disjoint_subsets (c.geometry.readWrite _ frameIn _ shRadix) subSt (fun _ h => h)
    stackOutput := disjoint_subsets (fun p hit => c.geometry.resultStack p hit.symm) subSt subOut
    stackCode := disjoint_subsets (c.geometry.readWrite _ frameIn _ shCode) subSt (fun _ h => h)
    stackMultiply := disjoint_subsets (c.geometry.readWrite _ frameIn _ shMul) subSt (fun _ h => h)
    stackConstants := disjoint_subsets (c.geometry.readWrite _ frameIn _ shConst) subSt (fun _ h => h)
    outputCode := disjoint_subsets (c.geometry.readWrite _ resultIn _ shCode) subOut (fun _ h => h)
    outputMultiply := disjoint_subsets (c.geometry.readWrite _ resultIn _ shMul) subOut (fun _ h => h)
    outputConstants := disjoint_subsets (c.geometry.readWrite _ resultIn _ shConst) subOut (fun _ h => h)
    outputRadix := disjoint_subsets (c.geometry.readWrite _ resultIn _ shRadix) subOut (fun _ h => h)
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

end Crypto.Kzg.CellChallenge.ARM64
