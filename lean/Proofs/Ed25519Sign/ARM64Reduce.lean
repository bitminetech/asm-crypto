import Proofs.Ed25519Sign.ARM64HashMemory
import Proofs.Ed25519ScalarReduce.ARMInvocation
import Proofs.SHA512OneShot.PermissionView

namespace Crypto.Ed25519.Sign.ARM64.Reduce

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice stackRegion_valid regionSlice_valid
  regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.ARM64 (Invocation Text poolRegion localsRegion inputRegion outputRegion scopeAt)

inductive Slot
  | nonce
  | challenge

def Slot.stage : Slot → Stage
  | .nonce => .nonceReduce
  | .challenge => .challengeReduce

def Slot.source : Slot → Nat
  | .nonce => 128
  | .challenge => 192

def Slot.destination : Slot → Nat
  | .nonce => 256
  | .challenge => 288

def childBase (base : Word) := base + 1040#64

theorem setup (slot : Slot) (base : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage))
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    entry.pc = childBase base ∧ entry.sp = s.sp ∧ entry.status = s.status ∧
    entry.readReg64 .x0 = s.sp + BitVec.ofNat 64 slot.source ∧
    entry.readReg64 .x1 = s.sp + BitVec.ofNat 64 slot.destination ∧
    entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite slot.stage + 4) := by
  have pcEq := congrArg State.pc project
  have spEq := congrArg State.sp project
  have statusEq := congrArg State.status project
  have reg (r : Reg) : entry.readReg64 r = (childEntry slot.stage s).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) project
  have input := reg .x0
  have output := reg .x1
  have link := reg .lr
  simp only [projection_pc, projection_sp, projection_status] at pcEq spEq statusEq
  cases slot <;>
    simp only [Slot.stage, Slot.source, Slot.destination, stageStart, stageSite] at pc pcEq spEq statusEq input output link ⊢ <;>
    simp (config := {decide := true}) [childBase, childEntry, callDelta, stageSite, stageSetup, stageStart,
      stageTarget, runDecoded, Crypto.Ed25519.PublicKey.ARM64.linkedBranch,
      execInstWithSvc, evalAddSub, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add, pc, BitVec.add_assoc,
      Crypto.Ed25519.Sign.ARM64.add] at pcEq spEq statusEq input output link ⊢ <;>
    exact ⟨pcEq, spEq, statusEq, input, output, link⟩

theorem regions (slot : Slot) (base root : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) (sp : s.sp = root - 576#64)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s)) :
    localsRegion entry = regionSlice (localFrame root) 992 224 ∧
    inputRegion entry = regionSlice (localFrame root) (1216 + slot.source) 64 ∧
    outputRegion entry = regionSlice (localFrame root) (1216 + slot.destination) 32 := by
  obtain ⟨_, stack, _, input, output, _⟩ := setup slot base s entry pc project
  have frameBase : (regionSlice (localFrame root) 1216 576).base = s.sp := by
    rw [localFrame, stackRegion_slice _ _ _ _ (by decide), sp]
  refine ⟨?_, ?_, ?_⟩
  · unfold localsRegion
    rw [stack, sp, localFrame, stackRegion_slice _ _ _ _ (by decide)]
    simp only [Crypto.HMACSHA256.stackRegion, BitVec.sub_sub]
    rfl
  · unfold inputRegion
    rw [input, ← frameBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  · unfold outputRegion
    rw [output, ← frameBase]
    simp only [regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

theorem pool_address (base : Word) : (poolRegion (childBase base)).base = base + 5912#64 := by
  change base + 1040#64 + 4872#64 = _
  rw [BitVec.add_assoc]
  rfl

abbrev Readable := Crypto.Ed25519.ScalarMul.ARM64.Readable

structure Images (base root : Word) (m : Arm64.Memory) : Prop where
  text : ∀ t : Text, (t.program (childBase base)).CodeLoaded m
  fits : ∀ t : Text, (t.region (childBase base)).Valid
  pool : Readable (poolRegion (childBase base)) m
  words : ∀ i : Fin 17, m.read64 ((poolRegion (childBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
    BitVec.ofNat 64 modulusWords[i.val]!
  stackText : ∀ t : Text, (localFrame root).Disjoint (t.region (childBase base))
  stackPool : (localFrame root).Disjoint (poolRegion (childBase base))

structure Footprint (scope : BorrowScope) (base root : Word) : Prop where
  frame : ∀ p, (localFrame root).Contains p → scope.exclusive p
  text : ∀ (t : Text) p, (t.region (childBase base)).Contains p → scope.protected p
  pool : ∀ p, (poolRegion (childBase base)).Contains p → scope.protected p

set_option maxRecDepth 12000 in
theorem Images.transferByRegion {base root a b} (images : Images base root a)
    (text : ∀ t : Text, ∀ p, (t.region (childBase base)).Contains p → b.cells p = a.cells p)
    (pool : ∀ p, (poolRegion (childBase base)).Contains p → b.cells p = a.cells p) : Images base root b := by
  refine ⟨?_, images.fits, ⟨images.pool.valid, ?_⟩, ?_, images.stackText, images.stackPool⟩
  · intro t
    apply codeLoaded_of_cells (images.text t)
    intro i hi
    have address : (t.program (childBase base)).base = (t.region (childBase base)).base := by cases t <;> rfl
    have length : (t.program (childBase base)).code.length = (t.region (childBase base)).bytes := by cases t <;> rfl
    rw [address]
    exact text t _ (caller_region_contains_offset _ (images.fits t) i (length ▸ hi))
  · intro p hit
    exact (Crypto.SHA512OneShot.read_one_of_cell (pool p hit)).trans (images.pool.read p hit)
  · intro i
    refine (readSized_cells_eq b a _ .X64 false ?_).trans (images.words i)
    intro j small
    change j < 8 at small
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ images.pool.valid (8 * i.val + j)
      (by change 8 * i.val + j < 136; have := i.isLt; omega)
    exact pool _ hit

theorem Images.transfer {base root a b} (images : Images base root a)
    {scope : BorrowScope} (owns : Footprint scope base root)
    (cells : SameCellsOn scope.protected a b) : Images base root b :=
  images.transferByRegion (fun t p hit => (cells p (owns.text t p hit)).symm)
    (fun p hit => (cells p (owns.pool p hit)).symm)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
def admit (slot : Slot) (base root : Word) (s entry : State)
    (pc : s.pc = base + BitVec.ofNat 64 (stageStart slot.stage)) (sp : s.sp = root - 576#64)
    (live : s.status = .Running) (align : base.toNat % 8 = 0)
    (project : CPUProjection entry = CPUProjection (childEntry slot.stage s))
    (stack : HashStack root entry.mem) (images : Images base root entry.mem) : Invocation (childBase base) := by
  have args := setup slot base s entry pc project
  have scratch := (regions slot base root s entry pc sp project).1
  have source := (regions slot base root s entry pc sp project).2.1
  have destination := (regions slot base root s entry pc sp project).2.2
  have stackEq : entry.sp = root - 576#64 := args.2.1.trans sp
  have aligned : entry.sp &&& 15#64 = 0#64 := by
    rw [stackEq]
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by have := stack.space; omega) (by decide) stack.aligned
  have stackMod : entry.sp.toNat % 16 = 0 := by
    have h := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at h
    change entry.sp.toNat &&& (2^4 - 1) = 0 at h
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h
  have frame := stackRegion_valid root 1792 stack.space
  have inputFit : 1216 + slot.source + 64 ≤ 1792 := by cases slot <;> decide
  have outputFit : 1216 + slot.destination + 32 ≤ 1792 := by cases slot <;> decide
  have scratchFit : 992 + 224 ≤ 1792 := by decide
  have localInside {p : Word} (hit : (localsRegion entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ frame scratchFit p (scratch ▸ hit)
  have outputInside {p : Word} (hit : (outputRegion entry).Contains p) : (localFrame root).Contains p :=
    regionSlice_inside _ _ _ frame outputFit p (destination ▸ hit)
  refine {
    cpu := entry, entry := args.1, live := args.2.2.1.trans live, code := images.text, codeValid := images.fits,
    pool := images.pool, poolWords := images.words,
    input := ⟨source.symm ▸ regionSlice_valid _ _ _ frame inputFit, fun p hit =>
      stack.readable p (regionSlice_inside _ _ _ frame inputFit p (source ▸ hit))⟩,
    stack := ⟨scratch.symm ▸ regionSlice_valid _ _ _ frame scratchFit, fun p hit => stack.readable p (localInside hit)⟩,
    outputValid := destination.symm ▸ regionSlice_valid _ _ _ frame outputFit, inputOutput := ?_,
    stackWrite := fun p hit => stack.writable p (localInside hit),
    outputWrite := fun p hit => stack.writable p (outputInside hit), stackInput := ?_, stackOutput := ?_,
    stackPool := fun p hit => images.stackPool p ⟨localInside hit.1, hit.2⟩,
    outputPool := fun p hit => images.stackPool p ⟨outputInside hit.1, hit.2⟩,
    stackCode := fun t p hit => images.stackText t p ⟨localInside hit.1, hit.2⟩,
    outputCode := fun t p hit => images.stackText t p ⟨outputInside hit.1, hit.2⟩,
    alignedStack := beq_iff_eq.mpr aligned, alignedReturn := ?_, inputAligned := ?_, outputAligned := ?_, poolAligned := ?_ }
  · rw [source, destination]
    exact regionSlices_disjoint _ _ _ _ _ frame (by cases slot <;> decide) outputFit
  · rw [scratch, source]
    exact regionSlices_disjoint _ _ _ _ _ frame (by cases slot <;> decide) inputFit
  · rw [scratch, destination]
    exact regionSlices_disjoint _ _ _ _ _ frame (by cases slot <;> decide) outputFit
  · rw [args.2.2.2.2.2, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod]
    have baseMod : base.toNat % 4 = 0 := by omega
    rw [baseMod]
    cases slot <;> decide
  · change (entry.readReg64 .x0).toNat % 8 = 0
    rw [args.2.2.2.1, ← args.2.1, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]
    have spMod : entry.sp.toNat % 8 = 0 := by omega
    rw [spMod]
    cases slot <;> decide
  · change (entry.readReg64 .x1).toNat % 8 = 0
    rw [args.2.2.2.2.1, ← args.2.1, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]
    have spMod : entry.sp.toNat % 8 = 0 := by omega
    rw [spMod]
    cases slot <;> decide
  · rw [pool_address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, align]
    decide

#print axioms admit
#print axioms Images.transfer

end Crypto.Ed25519.Sign.ARM64.Reduce
