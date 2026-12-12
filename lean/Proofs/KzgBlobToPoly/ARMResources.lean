import Proofs.KzgBlobToPoly.ARMLinked
import Proofs.BlsFp12Mul.ARMReadability

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

/-- The cursor state at the parser entry, after the real branch-and-link. -/
structure AtParser {base : Word} (c : Invocation base) (s : State) (i : Nat) : Prop where
  pc : s.pc = parserBase base
  live : s.status = .Running
  stack : s.sp = c.cpu.sp - 96#64
  output : s.readReg64 .x1 = (valueArea (c.cpu.readReg64 .x2) c.n i).base
  input : s.readReg64 .x0 = (valueArea (c.cpu.readReg64 .x0) c.n i).base
  link : s.readReg64 .lr = base + 64#64

structure ParserResources {base : Word} (c : Invocation base) (s : State) : Prop where
  loaded : ∀ image, (imageAt base image).CodeLoaded s.mem
  stackReadable : ∀ p, (frameArea c.cpu).Contains p → s.mem.canRead p 1 = true
  stackWritable : ∀ p, (frameArea c.cpu).Contains p → s.mem.canWrite p 1 = true
  outputWritable : ∀ p, (outputArea c.cpu c.n).Contains p → s.mem.canWrite p 1 = true
  inputReadable : ∀ p, (inputArea c.cpu c.n).Contains p → s.mem.canRead p 1 = true
  fixedReadable : ∀ r ∈ fixedRegions base c.cpu, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  radixMatch : (readLimbs s.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  constantsMatch : readLimbs s.mem (Child.constantsRegion (parserBase base)).base = modulusWords
  inverseMatch : s.mem.read64 ((Child.constantsRegion (parserBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse

private theorem mask_aligned (p : Word) (aligned : p.toNat % 16 = 0) :
    p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change p.toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

private theorem aligned_sub (sp : Word) (aligned : sp.toNat % 16 = 0)
    (size : Nat) (multiple : size % 16 = 0) (fits : size ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 size) &&& 15#64 = 0#64 :=
  mask_aligned _ (Crypto.HMACSHA256.stackRegion_aligned sp size aligned multiple fits)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def passing {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (cursor : AtParser c s i) (index : i < c.n) (res : ParserResources c s) :
    Parser.Passing (parserBase base) s := by
  have childStack : Crypto.Kzg.FrFromBytes.ARM64.stackRegion s = regionSlice (frameArea c.cpu) 0 128 := by
    change (⟨s.sp - 128#64, 128⟩ : Region) = ⟨c.cpu.sp - 224#64 + 0#64, 128⟩
    rw [cursor.stack, BitVec.sub_sub]
    simp only [BitVec.add_zero]; rfl
  have childOut : Crypto.Kzg.FrFromBytes.ARM64.outputRegion s =
      valueArea (c.cpu.readReg64 .x2) c.n i := by
    unfold Crypto.Kzg.FrFromBytes.ARM64.outputRegion
    rw [cursor.output]
    rfl
  have childIn : Crypto.Kzg.FrFromBytes.ARM64.inputRegion s =
      valueArea (c.cpu.readReg64 .x0) c.n i := by
    unfold Crypto.Kzg.FrFromBytes.ARM64.inputRegion
    rw [cursor.input]
    rfl
  have withinStack := fun p (hit : (Crypto.Kzg.FrFromBytes.ARM64.stackRegion s).Contains p) =>
    regionSlice_inside (frameArea c.cpu) 0 128 c.frame_valid (by change 0 + 128 ≤ 224; decide) p (childStack ▸ hit)
  have withinInput := fun p (hit : (Crypto.Kzg.FrFromBytes.ARM64.inputRegion s).Contains p) =>
    value_inside c.inputValid index p (childIn ▸ hit)
  have withinOutput := fun p (hit : (Crypto.Kzg.FrFromBytes.ARM64.outputRegion s).Contains p) =>
    value_inside c.outputValid index p (childOut ▸ hit)
  have text : Child.codeRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have multiply : Child.multiplyRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have constants : Child.constantsRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have radix : Child.radixRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have stackFixed {region : Region} (mem : region ∈ fixedRegions base c.cpu) :
      (Crypto.Kzg.FrFromBytes.ARM64.stackRegion s).Disjoint region :=
    fun p pair => c.stackFixed region mem p ⟨withinStack p pair.1, pair.2⟩
  have outputFixed {region : Region} (mem : region ∈ fixedRegions base c.cpu) :
      (Crypto.Kzg.FrFromBytes.ARM64.outputRegion s).Disjoint region :=
    fun p pair => c.outputFixed region mem p ⟨withinOutput p pair.1, pair.2⟩
  refine {
    live := cursor.live
    pc := cursor.pc
    image := res.loaded (.child .parser)
    multiplyImage := res.loaded (.child .multiply)
    stackAligned := ?_
    savedAligned := ?_
    localAligned := ?_
    returnAligned := ?_
    outputAligned := childOut.symm ▸ value_aligned _ _ _ c.outputAligned
    radixAligned := c.radixAligned
    constantAligned := c.modulusAligned
    codeValid := c.fixedValid _ text
    stackValid := childStack.symm ▸ regionSlice_valid (frameArea c.cpu) 0 128 c.frame_valid (by change 0 + 128 ≤ 224; decide)
    inputValid := childIn.symm ▸ value_valid c.inputValid index
    radixValid := c.fixedValid _ radix
    outputValid := childOut.symm ▸ value_valid c.outputValid index
    multiplyValid := c.fixedValid _ multiply
    constantsValid := c.fixedValid _ constants
    stackInput := fun p pair => c.stackInput p ⟨withinStack p pair.1, withinInput p pair.2⟩
    outputInput := fun p pair => c.outputInput p ⟨withinOutput p pair.1, withinInput p pair.2⟩
    stackRadix := stackFixed radix
    stackOutput := fun p pair => c.stackOutput p ⟨withinStack p pair.1, withinOutput p pair.2⟩
    stackCode := stackFixed text
    stackMultiply := stackFixed multiply
    stackConstants := stackFixed constants
    outputCode := outputFixed text
    outputMultiply := outputFixed multiply
    outputConstants := outputFixed constants
    outputRadix := outputFixed radix
    readInput := fun p hit => res.inputReadable p (withinInput p hit)
    readRadix := res.fixedReadable _ radix
    readConstants := res.fixedReadable _ constants
    readStack := fun p hit => res.stackReadable p (withinStack p hit)
    writeStack := fun p hit => res.stackWritable p (withinStack p hit)
    writeOutput := fun p hit => res.outputWritable p (withinOutput p hit)
    radixMatch := res.radixMatch
    constantsMatch := res.constantsMatch
    inverseMatch := res.inverseMatch
  }
  · unfold Arm64.State.spAligned
    rw [beq_iff_eq, cursor.stack]
    exact aligned_sub _ c.stackAligned 96 (by decide) (by have := c.stackSpace; omega)
  · rw [cursor.stack, BitVec.sub_sub]
    exact aligned_sub _ c.stackAligned 192 (by decide) (by have := c.stackSpace; omega)
  · change (s.sp - 128#64) &&& 15#64 = 0#64
    rw [cursor.stack, BitVec.sub_sub]
    exact aligned_sub _ c.stackAligned 224 (by decide) c.stackSpace
  · have codeAligned := (codeLoaded_iff.mp (res.loaded .wrapper)).1
    change base.toNat % 4 = 0 at codeAligned
    rw [cursor.link]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    rw [Nat.add_mod, codeAligned]

theorem path_readable {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) (p : Word) (n : Nat)
    (read : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | step admitted _ _ _ _ ih =>
    apply ih
    cases admitted with
    | localStep allowed => exact Crypto.BlsFp12Mul.ARM64.local_readable _ allowed _ p n read
    | call => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

theorem path_writable {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) (p : Word) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, run.keeps_permissions, ih]

theorem Invocation.resources {base : Word} (c : Invocation base) : ParserResources c c.cpu :=
  ⟨c.loaded, c.stackReadable, c.stackWritable, c.outputWritable, c.inputReadable, c.fixedReadable,
    c.radixMatch, c.constantsMatch, c.inverseMatch⟩

theorem read_limbs_same {m n : Arm64.Memory} {r : Region} (valid : r.Valid) (size : 32 ≤ r.bytes)
    (frame : ∀ p, r.Contains p → m.cells p = n.cells p) :
    readLimbs m r.base = readLimbs n r.base := by
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 (r.base + BitVec.ofNat 64 off) = n.read64 (r.base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

theorem ParserResources.advance {base : Word} {c : Invocation base} {s out : State}
    {events : List InstructionObservation} (res : ParserResources c s)
    (run : LinkedExecution (imageAt base) s events out)
    (fixed : ∀ r ∈ fixedRegions base c.cpu, ∀ p, r.Contains p → out.mem.cells p = s.mem.cells p) :
    ParserResources c out := by
  have constants : Child.constantsRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have radix : Child.radixRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  refine ⟨fun tag => run.keeps_code (res.loaded tag), fun p hit => path_readable run p 1 (res.stackReadable p hit),
    fun p hit => (path_writable run p 1).trans (res.stackWritable p hit),
    fun p hit => (path_writable run p 1).trans (res.outputWritable p hit),
    fun p hit => path_readable run p 1 (res.inputReadable p hit),
    fun r member p hit => path_readable run p 1 (res.fixedReadable r member p hit),
    ?_, ?_, ?_⟩
  · rw [read_limbs_same (c.fixedValid _ radix) (by change 32 ≤ 32; decide) (fixed _ radix)]
    exact res.radixMatch
  · rw [read_limbs_same (c.fixedValid _ constants) (by change 32 ≤ 40; decide) (fixed _ constants)]
    exact res.constantsMatch
  · rw [← res.inverseMatch]
    apply read64_eq_of_cells
    intro i
    apply fixed _ constants
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine caller_region_contains_offset _ (c.fixedValid _ constants) _ ?_
    have := i.isLt
    change 32 + i.val < 40
    omega

end Crypto.Kzg.BlobToPoly.ARM64
