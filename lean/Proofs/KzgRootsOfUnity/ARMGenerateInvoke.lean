import Proofs.KzgRootsOfUnity.ARMResources
import Proofs.KzgRootsOfUnity.ARMCallSites

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_aligned frame_base_end)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private abbrev generatorScope (base : Word) (entry : State) (order : Nat) (_ : State) : BorrowScope :=
  scope base entry order

private theorem add_aligned {base : Word} {alignment : Nat} (parts : alignment ∣ 2 ^ 64)
    (baseAligned : base.toNat % alignment = 0) (off : Word) (offAligned : off.toNat % alignment = 0) :
    (base + off).toNat % alignment = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ parts, Nat.add_mod, baseAligned, offAligned]
  simp

private theorem generator_contains {entry t : State} (stack : t.sp = locals entry)
    (output : t.readReg64 .x0 = locals entry + 32#64) :
    Crypto.Kzg.FrFromU64.ARM64.stackRegion t = regionSlice (frameArea entry) 32 128 ∧
    Crypto.Kzg.FrFromU64.ARM64.outputRegion t = regionSlice (frameArea entry) 192 32 := by
  constructor
  · rw [lower_generator_area, Crypto.Kzg.FrFromU64.ARM64.stackRegion]
    unfold Crypto.Kzg.FrFromU64.ARM64.locals
    rw [stack]
    rfl
  · rw [scratch_argument, Crypto.Kzg.FrFromU64.ARM64.outputRegion, output]

set_option maxRecDepth 8192 in
theorem generator_invocation {base : Word} {entry t : State} {order : Nat}
    (call : Invocation base entry order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) entry events t)
    (pc : t.pc = fromU64Base base) (stack : t.sp = locals entry)
    (output : t.readReg64 .x0 = locals entry + 32#64) (link : t.readReg64 .lr = base + 0x80#64)
    (live : t.status = .Running) :
    ∃ c : Crypto.Kzg.FrFromU64.ARM64.Invocation (fromU64Base base) (generatorScope base entry order), c.cpu = t := by
  let generator := fromU64Base base
  let localStack := Crypto.Kzg.FrFromU64.ARM64.stackRegion t
  let result := Crypto.Kzg.FrFromU64.ARM64.outputRegion t
  let function := Crypto.Kzg.FrFromU64.ARM64.codeRegion generator
  let multiply := Crypto.Kzg.FrFromU64.ARM64.multiplyRegion generator
  let radix := Crypto.Kzg.FrFromU64.ARM64.radixRegion generator
  let constants := Crypto.Kzg.FrFromU64.ARM64.constantsRegion generator
  obtain ⟨stackEq, argEq⟩ := generator_contains stack output
  have codeMem : function ∈ fixedRegions base := by simp [function, generator, fixedRegions]
  have mulMem : multiply ∈ fixedRegions base := by
    simp [multiply, generator, Crypto.Kzg.FrFromU64.ARM64.multiplyRegion, call_from_u64_multiply, fixedRegions]
  have radixMem : radix ∈ fixedRegions base := by simp [radix, generator, fixedRegions]
  have constantMem : constants ∈ fixedRegions base := by
    simp [constants, generator, Crypto.Kzg.FrFromU64.ARM64.constantsRegion, call_from_u64_multiply, fixedRegions]
  have stackInside (p : Word) (member : localStack.Contains p) : (frameArea entry).Contains p := by
    rw [show localStack = _ from stackEq] at member
    exact regionSlice_inside _ _ _ call.frameValid (by decide : 32 + 128 ≤ 320) p member
  have resultInside (p : Word) (member : result.Contains p) : (frameArea entry).Contains p := by
    rw [show result = _ from argEq] at member
    exact regionSlice_inside _ _ _ call.frameValid (by decide : 192 + 32 ≤ 320) p member
  have stackValid : localStack.Valid := by
    rw [show localStack = _ from stackEq]
    exact regionSlice_valid _ _ _ call.frameValid (by decide : 32 + 128 ≤ 320)
  have resultValid : result.Valid := by
    rw [show result = _ from argEq]
    exact regionSlice_valid _ _ _ call.frameValid (by decide : 192 + 32 ≤ 320)
  have both : localStack.Disjoint result := by
    rw [show localStack = _ from stackEq, show result = _ from argEq]
    exact regionSlices_disjoint _ _ _ _ _ call.frameValid (by decide) (by decide : 192 + 32 ≤ 320)
  have stackFixed {region : Region} (fixed : region ∈ fixedRegions base) : localStack.Disjoint region :=
    disjoint_subsets (call.stackFixed region fixed) stackInside (fun _ h => h)
  have resultFixed {region : Region} (fixed : region ∈ fixedRegions base) : result.Disjoint region :=
    disjoint_subsets (call.stackFixed region fixed) resultInside (fun _ h => h)
  have rootAlign : (locals entry).toNat % 16 = 0 :=
    stackRegion_aligned _ 160 call.stackAlignment (by decide) (by have := call.enoughStack; omega)
  have frameEnd := frame_base_end entry.sp 160 (by have := call.enoughStack; omega)
  have capacity : 128 ≤ (locals entry).toNat := by
    change (locals entry).toNat + 160 = entry.sp.toNat at frameEnd
    have := call.enoughStack
    omega
  have r2 : readLimbs t.mem radix.base = readLimbs entry.mem radix.base := block_read_same radix (call.validFixed _ radixMem) (by change 32 ≤ 32; decide)
    (call.fixed_cell path radixMem)
  have modulus : readLimbs t.mem constants.base = readLimbs entry.mem constants.base := block_read_same constants (call.validFixed _ constantMem) (by change 32 ≤ 40; decide)
    (call.fixed_cell path constantMem)
  have inverse : t.mem.read64 (constants.base + 32#64) = entry.mem.read64 (constants.base + 32#64) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.fixed_cell path constantMem _
      (caller_region_contains_offset _ (call.validFixed _ constantMem) _
        (by change 32 + i.val < 40; have := i.isLt; omega))
  refine ⟨{
    cpu := t
    live := live
    pc := pc
    image := path.keeps_code (call.loaded .fromU64 (.inr (.inl rfl)))
    multiplyImage := ?_
    stackAligned := ?_
    savedAligned := ?_
    localAligned := ?_
    returnAligned := ?_
    radixAligned := ?_
    outputAligned := ?_
    constantAligned := ?_
    codeValid := call.validFixed _ codeMem
    stackValid := stackValid
    radixValid := call.validFixed _ radixMem
    outputValid := resultValid
    multiplyValid := call.validFixed _ mulMem
    constantsValid := call.validFixed _ constantMem
    stackRadix := stackFixed radixMem
    stackOutput := both
    stackCode := stackFixed codeMem
    stackMultiply := stackFixed mulMem
    stackConstants := stackFixed constantMem
    outputCode := resultFixed codeMem
    outputMultiply := resultFixed mulMem
    outputConstants := resultFixed constantMem
    outputRadix := resultFixed radixMem
    readRadix := fun p h => readable_after path p 1 (call.literalRead _ radixMem p h)
    readConstants := fun p h => readable_after path p 1 (call.literalRead _ constantMem p h)
    readStack := fun p h => readable_after path p 1 (call.stackRead p (stackInside p h))
    writeStack := ?_
    writeOutput := ?_
    radixMatch := ?_
    constantsMatch := ?_
    inverseMatch := ?_
    permissions := call.path_permissions path }, rfl⟩
  · rw [call_from_u64_multiply]
    exact path.keeps_code (call.loaded .multiply (.inr (.inr (.inr rfl))))
  · simp [Arm64.State.spAligned, stack, aligned_mask rootAlign]
  · rw [stack]
    exact aligned_mask (stackRegion_aligned _ 96 rootAlign (by decide) (by omega))
  · change (t.sp - 128#64) &&& 15#64 = _
    rw [stack]
    exact aligned_mask (stackRegion_aligned _ 128 rootAlign (by decide) capacity)
  · rw [link]
    exact add_aligned (by decide) (by have := call.sourceAlignment; omega) _ (by decide)
  · change (base + BitVec.ofInt 64 arm64FromU64Delta + BitVec.ofNat 64 Crypto.Kzg.FrFromU64.arm64R2Offset).toNat % 8 = 0
    rw [BitVec.add_assoc]
    exact add_aligned (by decide) call.sourceAlignment _ (by decide)
  · change (t.readReg64 .x0).toNat % 8 = 0
    rw [output]
    exact add_aligned (by decide) (by omega) _ (by decide)
  · change (constants.base.toNat % 8) = 0
    have place : constants = Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base) := by
      simp [constants, generator, Crypto.Kzg.FrFromU64.ARM64.constantsRegion, call_from_u64_multiply]
    rw [place, Crypto.Kzg.FrMul.ARM64.modulusRegion, multiplyBase, BitVec.add_assoc]
    exact add_aligned (by decide) call.sourceAlignment _ (by decide)
  · intro p h
    rw [writable_after path]
    exact call.stackWrite p (stackInside p h)
  · intro p h
    rw [writable_after path]
    exact call.stackWrite p (resultInside p h)
  · change (readLimbs t.mem radix.base).value = _
    rw [r2]
    exact call.radixBytes
  · change readLimbs t.mem constants.base = _
    rw [modulus]
    unfold constants generator
    simpa only [Crypto.Kzg.FrFromU64.ARM64.constantsRegion, call_from_u64_multiply] using call.modulusBytes
  · change t.mem.read64 (constants.base + 32#64) = _
    rw [inverse]
    unfold constants generator
    simpa only [Crypto.Kzg.FrFromU64.ARM64.constantsRegion, call_from_u64_multiply] using call.inverseBytes

end Crypto.Kzg.RootsOfUnity.ARM64
