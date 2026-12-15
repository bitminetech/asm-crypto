import Proofs.Secp256k1PointAffine.ARMInvocation
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  disjoint_subsets stackRegion stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.ARM64 (stack leftInput publicInput constants destination modulusValue inverseWord originalBase exponentInput)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def inverseArea (s : State) := regionSlice (stackBuffer s) 192 32
def oneArea (s : State) := regionSlice (stackBuffer s) 224 32
def savedArea (s : State) := regionSlice (stackBuffer s) 288 48
def nestedStack (s : State) := regionSlice (stackBuffer s) 0 192
def zArea (s : State) := regionSlice (inputBuffer s) 64 32

theorem Invocation.entry_outside {base : BitVec 64} {s : State} (c : Invocation base s)
    (opened : Opened (base := base) s (openFrame s)) (seeded : Seeded (openFrame s) (seedFrame s))
    (entered : PowerEntry base (seedFrame s) (powerEntry s)) (p : BitVec 64)
    (outside : ¬(stackBuffer s).Contains p) : (powerEntry s).mem.cells p = s.mem.cells p := by
  have saved : (savedArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.valid (by change 288 + 48 ≤ 336; decide)
  have raw : (oneArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.valid (by change 224 + 32 ≤ 336; decide)
  have beforeSaved : ¬(savedArea s).Contains p :=
    fun h => outside (regionSlice_inside _ _ _ c.stackRead.valid (by change 288 + 48 ≤ 336; decide) p h)
  have beforeRaw : ¬(oneArea s).Contains p :=
    fun h => outside (regionSlice_inside _ _ _ c.stackRead.valid (by change 224 + 32 ≤ 336; decide) p h)
  have savedBase : (savedArea s).base = s.sp - 48#64 := by
    unfold savedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
  have rawBase : (oneArea s).base = (openFrame s).sp + 32#64 := by
    rw [opened.stack]
    unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.sp - 112#64 = s.sp - 144#64 + 32#64
    bv_omega
  have savedDelta := caller_outside_delta _ saved p beforeSaved
  have rawDelta := caller_outside_delta _ raw p beforeRaw
  rw [savedBase] at savedDelta
  rw [rawBase] at rawDelta
  rw [entered.memory, seeded.memory, opened.memory]
  exact (writeWords_outside _ _ _ 4 _ rawDelta).trans (writeWords_outside _ _ _ 6 _ savedDelta)

theorem Invocation.power_ready {base : BitVec 64} {s : State} (c : Invocation base s) {trace}
    (entryPath : LinkedExecution (imageAt base) s trace (powerEntry s))
    (opened : Opened (base := base) s (openFrame s))
    (seeded : Seeded (openFrame s) (seedFrame s))
    (entry : PowerEntry base (seedFrame s) (powerEntry s)) :
    PowerReady base (powerEntry s) ∧ modulusValue (powerEntry s) = prime ∧
      originalBase (powerEntry s) = (readLimbs s.mem (zArea s).base).value ∧
      exponentInput (powerEntry s) = PointAffine.exponent := by
  let t := powerEntry s
  have sp : t.sp = s.sp - 144#64 := entry.frame.stack.trans (seeded.frame.stack.trans opened.stack)
  have childStack : stack t = nestedStack s := by
    change stackRegion t.sp 192 = regionSlice (stackRegion s.sp 336) 0 192
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.sp - 144#64 - 192#64, 192⟩ : Region) = ⟨s.sp - 336#64, 192⟩
    rw [BitVec.sub_sub]
    rfl
  have dest : destination t = inverseArea s := by
    unfold destination inverseArea stackBuffer
    rw [entry.output, seeded.frame.stack, opened.stack, stackRegion_slice _ _ _ _ (by decide)]
  have input : leftInput t = zArea s := by
    unfold leftInput zArea regionSlice
    rw [entry.input, seeded.frame.input, opened.input]
    rfl
  have config : constants t = modulusTable base := by
    unfold constants modulusTable
    rw [entry.modulus, seeded.frame.modulus, opened.modulus]
  have expArea : publicInput t = exponentTable base := by
    unfold publicInput exponentTable
    rw [entry.exponent]
  have childWithin : ∀ p, (stack t).Contains p → (stackBuffer s).Contains p := by
    rw [childStack]
    exact regionSlice_inside _ _ _ c.stackRead.valid (by change 0 + 192 ≤ 336; decide)
  have destWithin : ∀ p, (destination t).Contains p → (stackBuffer s).Contains p := by
    rw [dest]
    exact regionSlice_inside _ _ _ c.stackRead.valid (by change 192 + 32 ≤ 336; decide)
  have inputWithin : ∀ p, (leftInput t).Contains p → (inputBuffer s).Contains p := by
    rw [input]
    exact regionSlice_inside _ _ _ c.input.valid (by change 64 + 32 ≤ 96; decide)
  have inputFit : (leftInput t).Valid := by
    rw [input]
    exact regionSlice_valid _ _ _ c.input.valid (by change 64 + 32 ≤ 96; decide)
  have memory (r : Region) (apart : (stackBuffer s).Disjoint r) : ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p :=
    fun p h => c.entry_outside opened seeded entry p (fun stack => apart p ⟨stack, h⟩)
  have pWord : modulusValue t = prime := by
    change (readLimbs t.mem (constants t).base).value = prime
    rw [config]
    exact (congrArg _ (by simpa using read_limbs_on c.table.valid (memory _ c.stackTable) 0 (by change 0 + 32 ≤ 104; decide))).trans c.primeWord
  have invWord : Crypto.Secp256k1.ModPow.ARM64.inverseWord t = 0xd838091dd2253531 := by
    change (t.mem.read64 ((constants t).base + 32#64)).toNat = 0xd838091dd2253531
    rw [config]
    exact (congrArg BitVec.toNat (read_word_on c.table.valid (memory _ c.stackTable) 32 (by change 32 + 8 ≤ 104; decide))).trans c.inverseWord
  have zWord : originalBase t = (readLimbs s.mem (zArea s).base).value := by
    change (readLimbs t.mem (leftInput t).base).value = _
    rw [input]
    exact congrArg _ (read_limbs_on c.input.valid (memory _ c.stackInput) 64 (by change 64 + 32 ≤ 96; decide))
  have expWord : exponentInput t = PointAffine.exponent := by
    change (readLimbs t.mem (publicInput t).base).value = _
    rw [expArea]
    exact (congrArg _ (by simpa using read_limbs_on c.exponent.valid (memory _ c.stackExponent) 0 (by change 0 + 32 ≤ 32; decide))).trans c.exponentWord
  have stackMod : t.sp.toNat % 16 = 0 := by
    rw [sp]
    exact stackRegion_aligned s.sp 144 c.stackAlignment (by decide) (by have := c.stackAvailable; omega)
  have frameEnd := frame_base_end s.sp 144 (by have := c.stackAvailable; omega)
  have framePerm := retains_readable entryPath (stackBuffer s) c.stackRead
  have frameWrite := retains_writable entryPath (stackBuffer s) c.stackWrite
  have inputPerm := retains_readable entryPath (inputBuffer s) c.input
  have publicPerm := retains_readable entryPath (exponentTable base) c.exponent
  have constantsPerm := retains_readable entryPath (modulusTable base) c.table
  refine ⟨{
    pc := entry.pc
    alive := entry.live
    code := entryPath.keeps_code (c.loaded _)
    child := entryPath.keeps_code (c.loaded _)
    validCode := c.powerCodeValid
    validChild := c.multiplyCodeValid
    stackSize := by rw [sp]; have := c.stackAvailable; omega
    stackAlignment := stackMod
    returnAlignment := ?_
    baseAlignment := ?_
    exponentAlignment := expArea.symm ▸ c.exponentAlignment
    tableAlignment := config.symm ▸ c.constantsAlignment
    outputAlignment := ?_
    baseValid := inputFit
    exponentValid := expArea.symm ▸ c.exponent.valid
    tableValid := config.symm ▸ c.table.valid
    outputValid := ?_
    stackBase := disjoint_subsets c.stackInput childWithin inputWithin
    stackExponent := disjoint_subsets c.stackExponent childWithin (fun _ h => expArea ▸ h)
    stackTable := disjoint_subsets c.stackTable childWithin (fun _ h => config ▸ h)
    stackOutput := ?_
    stackCode := disjoint_subsets c.stackPowerCode childWithin (fun _ h => h)
    stackChild := disjoint_subsets c.stackMultiplyCode childWithin (fun _ h => h)
    outputBase := disjoint_subsets c.stackInput destWithin inputWithin
    outputExponent := disjoint_subsets c.stackExponent destWithin (fun _ h => expArea ▸ h)
    outputTable := disjoint_subsets c.stackTable destWithin (fun _ h => config ▸ h)
    outputCode := disjoint_subsets c.stackPowerCode destWithin (fun _ h => h)
    outputChild := disjoint_subsets c.stackMultiplyCode destWithin (fun _ h => h)
    stackRead := fun p h => framePerm.read p (childWithin p h)
    stackWrite := fun p h => frameWrite.write p (childWithin p h)
    baseRead := fun p h => inputPerm.read p (inputWithin p h)
    expRead := fun p h => publicPerm.read p (expArea ▸ h)
    tableRead := fun p h => constantsPerm.read p (config ▸ h)
    outputWrite := fun p h => frameWrite.write p (destWithin p h)
    modulo := ?_
    baseReduced := by rw [pWord, zWord]; exact c.canonical 2
    tableOne := ?_ }, pWord, zWord, expWord⟩
  · rw [entry.link, BitVec.toNat_add]
    change (base.toNat + 64) % 2^64 % 4 = 0
    have h : base.toNat % 4 = 0 := (Crypto.ARM64.Imported.codeLoaded_iff.mp (c.loaded .wrapper)).1
    omega
  · rw [input]
    change ((inputBuffer s).base + 64#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change ((inputBuffer s).base.toNat + 64) % 2^64 % 8 = 0
    have := c.inputAlignment
    omega
  · change (t.readReg64 .x3).toNat % 8 = 0
    rw [entry.output, ← entry.frame.stack]
    change t.sp.toNat % 8 = 0
    omega
  · rw [dest]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 192 + 32 ≤ 336; decide)
  · rw [childStack, dest]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by change 0 + 192 ≤ 192; decide)
      (by change 192 + 32 ≤ 336; decide)
  · rw [pWord, invWord]
    constructor <;> decide +kernel
  · change (readLimbs t.mem ((constants t).base + 40#64)).value = _
    rw [config, pWord]
    exact (congrArg _ (read_limbs_on c.table.valid (memory _ c.stackTable) 40 (by change 40 + 32 ≤ 104; decide))).trans c.oneWord

end Crypto.Secp256k1.PointAffine.ARM64
