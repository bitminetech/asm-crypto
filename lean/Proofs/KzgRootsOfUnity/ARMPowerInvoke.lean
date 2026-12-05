import Proofs.KzgRootsOfUnity.ARMGenerateInvoke

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encoded_canonical encodeValue)
open Crypto.Kzg.FrInverse.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure PowerArgs (entry t : State) (e : ExponentWords) : Prop where
  stack : t.sp = locals entry
  dest : t.readReg64 .x0 = locals entry + 32#64
  point : t.readReg64 .x1 = locals entry + 32#64
  exponentPtr : t.readReg64 .x2 = locals entry
  exponentValue : ∀ i < 4, t.mem.read64 (locals entry + BitVec.ofNat 64 (8 * i)) = e.word i
  value : (readLimbs t.mem (locals entry + 32#64)).value = encodeValue generator

set_option maxRecDepth 8192 in
theorem power_invocation {base : Word} {entry t : State} {order : Nat} {e : ExponentWords}
    (call : Invocation base entry order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) entry events t) (args : PowerArgs entry t e)
    (pc : t.pc = powerBase base) (live : t.status = .Running) :
    Crypto.Kzg.FrInverse.ARM64.PowerInputs (powerAnchor base) t e := by
  let stack := Crypto.Kzg.FrInverse.ARM64.localArea t
  let source := Crypto.Kzg.FrInverse.ARM64.sourceArea t
  let dest := Crypto.Kzg.FrInverse.ARM64.outputArea t
  let exponent := Crypto.Kzg.FrInverse.ARM64.literalExponent t
  let one := Crypto.Kzg.FrInverse.ARM64.literalOne t
  let pool := Crypto.Kzg.FrInverse.ARM64.poolRegion (powerAnchor base)
  have onePlace : one = Crypto.Kzg.FrInverse.ARM64.linkedOne (powerAnchor base) := by
    simp only [one, Crypto.Kzg.FrInverse.ARM64.literalOne, Crypto.Kzg.FrInverse.ARM64.linkedOne, pc, exact_power]
  have poolPlace : pool = Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base) := by
    change Crypto.Kzg.FrMul.ARM64.modulusRegion (Crypto.Kzg.FrInverse.ARM64.productBase (powerAnchor base)) = _
    rw [power_anchor_multiply]
  have stackPlace : stack = regionSlice (frameArea entry) 0 160 := by
    rw [lower_power_area]
    change (⟨t.sp - 160#64, 160⟩ : Region) = _
    rw [args.stack]
    rfl
  have sourcePlace : source = regionSlice (frameArea entry) 192 32 := by
    rw [scratch_argument]
    change (⟨t.readReg64 .x1, 32⟩ : Region) = _
    rw [args.point]
  have destPlace : dest = source := by
    change (⟨t.readReg64 .x0, 32⟩ : Region) = ⟨t.readReg64 .x1, 32⟩
    rw [args.dest, args.point]
  have expPlace : exponent = regionSlice (frameArea entry) 160 32 := by
    rw [scratch_exponent]
    change (⟨t.readReg64 .x2, 32⟩ : Region) = _
    rw [args.exponentPtr]
  have oneMem : one ∈ fixedRegions base := by rw [onePlace]; simp [fixedRegions]
  have poolMem : pool ∈ fixedRegions base := by rw [poolPlace]; simp [fixedRegions]
  have stackInside : ∀ p, stack.Contains p → (frameArea entry).Contains p := by
    rw [stackPlace]
    exact regionSlice_inside _ _ _ call.frameValid (by change 0 + 160 ≤ 320; decide)
  have sourceInside : ∀ p, source.Contains p → (frameArea entry).Contains p := by
    rw [sourcePlace]
    exact regionSlice_inside _ _ _ call.frameValid (by change 192 + 32 ≤ 320; decide)
  have expInside : ∀ p, exponent.Contains p → (frameArea entry).Contains p := by
    rw [expPlace]
    exact regionSlice_inside _ _ _ call.frameValid (by change 160 + 32 ≤ 320; decide)
  have rootAlign : (locals entry).toNat % 16 = 0 :=
    stackRegion_aligned _ 160 call.stackAlignment (by decide) (by have := call.enoughStack; omega)
  have room : 160 ≤ (locals entry).toNat := by
    have e := frame_base_end entry.sp 160 (by have := call.enoughStack; omega)
    change (locals entry).toNat + 160 = entry.sp.toNat at e
    have := call.enoughStack
    omega
  have oneBytes : readLimbs t.mem one.base = readLimbs entry.mem one.base := block_read_same one (call.validFixed _ oneMem) (by change 32 ≤ 32; decide)
    (call.fixed_cell path oneMem)
  have modBytes : readLimbs t.mem pool.base = readLimbs entry.mem pool.base := block_read_same pool (call.validFixed _ poolMem) (by change 32 ≤ 40; decide)
    (call.fixed_cell path poolMem)
  have inverseBytes : t.mem.read64 (pool.base + 32#64) = entry.mem.read64 (pool.base + 32#64) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.fixed_cell path poolMem _
      (caller_region_contains_offset _ (call.validFixed _ poolMem) _
        (by change 32 + j.val < 40; have := j.isLt; omega))
  refine {
    live := live
    pc := by rw [exact_power]; exact pc
    power := ?_
    multiply := ?_
    aligned := by simp [Arm64.State.spAligned, args.stack, aligned_mask rootAlign]
    savedAligned := ?_
    stack := ?_
    source := ?_
    output := ?_
    one := call.validFixed _ oneMem
    exponent := ?_
    pool := call.validFixed _ poolMem
    stackSource := ?_
    stackOutput := ?_
    stackOne := disjoint_subsets (call.stackFixed one oneMem) stackInside (fun _ h => h)
    stackExponent := ?_
    stackModulus := disjoint_subsets (call.stackFixed pool poolMem) stackInside (fun _ h => h)
    stackWrite := ?_
    stackRead := fun p h => readable_after path p 1 (call.stackRead p (stackInside p h))
    sourceRead := fun p h => readable_after path p 1 (call.stackRead p (sourceInside p h))
    outputWrite := ?_
    oneRead := fun p h => readable_after path p 1 (call.literalRead _ oneMem p h)
    exponentRead := fun p h => readable_after path p 1 (call.stackRead p (expInside p h))
    modulusRead := fun p h => readable_after path p 1 (call.literalRead _ poolMem p h)
    oneMatch := ?_
    exponentMatch := ?_
    modulusMatch := ?_
    inverseMatch := ?_
    canonical := ?_ }
  · change (Crypto.Kzg.FrInverse.ARM64.powerImage
      (Crypto.Kzg.FrInverse.ARM64.powerBase (powerAnchor base))).CodeLoaded t.mem
    rw [exact_power]
    exact path.keeps_code (call.loaded .power (.inr (.inr (.inl rfl))))
  · change (Crypto.Kzg.FrMul.ARM64.program
      (Crypto.Kzg.FrInverse.ARM64.productBase (powerAnchor base))).CodeLoaded t.mem
    rw [power_anchor_multiply]
    exact path.keeps_code (call.loaded .multiply (.inr (.inr (.inr rfl))))
  · rw [args.stack]
    exact aligned_mask (stackRegion_aligned _ 96 rootAlign (by decide) (by omega))
  · change stack.Valid
    rw [stackPlace]
    exact regionSlice_valid _ _ _ call.frameValid (by change 0 + 160 ≤ 320; decide)
  · change source.Valid
    rw [sourcePlace]
    exact regionSlice_valid _ _ _ call.frameValid (by change 192 + 32 ≤ 320; decide)
  · change dest.Valid
    rw [destPlace, sourcePlace]
    exact regionSlice_valid _ _ _ call.frameValid (by change 192 + 32 ≤ 320; decide)
  · change exponent.Valid
    rw [expPlace]
    exact regionSlice_valid _ _ _ call.frameValid (by change 160 + 32 ≤ 320; decide)
  · change stack.Disjoint source
    rw [stackPlace, sourcePlace]
    exact regionSlices_disjoint _ _ _ _ _ call.frameValid (by decide) (by change 192 + 32 ≤ 320; decide)
  · change stack.Disjoint dest
    rw [destPlace, stackPlace, sourcePlace]
    exact regionSlices_disjoint _ _ _ _ _ call.frameValid (by decide) (by change 192 + 32 ≤ 320; decide)
  · change stack.Disjoint exponent
    rw [stackPlace, expPlace]
    exact regionSlices_disjoint _ _ _ _ _ call.frameValid (by decide) (by change 160 + 32 ≤ 320; decide)
  · intro p h
    rw [writable_after path]
    exact call.stackWrite p (stackInside p h)
  · intro p h
    rw [writable_after path]
    exact call.stackWrite p (sourceInside p (destPlace ▸ h))
  · change readLimbs t.mem one.base = _
    rw [oneBytes, onePlace]
    exact call.powerOneBytes
  · intro i fits
    change t.mem.read64 (t.readReg64 .x2 + BitVec.ofNat 64 (8 * i)) = _
    rw [args.exponentPtr]
    exact args.exponentValue i fits
  · change readLimbs t.mem pool.base = _
    rw [modBytes, poolPlace]
    exact call.modulusBytes
  · change t.mem.read64 (pool.base + 32#64) = _
    rw [inverseBytes, poolPlace]
    exact call.inverseBytes
  · change (readLimbs t.mem (t.readReg64 .x1)).value < _
    rw [args.point, args.value]
    exact encoded_canonical _

end Crypto.Kzg.RootsOfUnity.ARM64
