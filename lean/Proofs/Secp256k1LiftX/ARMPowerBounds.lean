import Proofs.Secp256k1LiftX.ARMValues
import Proofs.Secp256k1LiftX.ARMPowerInvocation
import Proofs.Secp256k1LiftX.ARMAccess

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  disjoint_subsets stackRegion stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.Secp256k1.ModPow.ARM64 (stack leftInput publicInput constants destination modulusValue inverseWord originalBase exponentInput)

open Crypto.ARM64.Linked (LinkedExecution)

theorem Invocation.power_ready {base : BitVec 64} {s : State} (c : Invocation base s) {u t : State} {trace}
    (path : LinkedExecution (imageAt base) s trace t)
    (e : Engine base s u (before (keyX s) 4))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 4))
    (entry : EnteredCall 4 base u t) :
    PowerReady base t ∧ modulusValue t = prime ∧
      originalBase t = left (keyX s) 4 ∧ exponentInput t = LiftX.exponent := by
  have addr := e.regs.addresses 4 site entry
  have val := addr.values (c.prepared e entry)
  have mWord : modulusValue t = prime := val.modulus
  have iWord : Crypto.Secp256k1.ModPow.ARM64.inverseWord t = 0xd838091dd2253531 := val.inverse
  have zWord : originalBase t = left (keyX s) 4 := val.leftWord
  have expWord : exponentInput t = LiftX.exponent := val.rightWord
  have sp : t.sp = s.sp - 288#64 := by
    rw [entry.stack,e.regs.stack,locals_base]
  have childStack : stack t = regionSlice (stackBuffer s) 0 192 := by
    change stackRegion t.sp 192 = regionSlice (stackRegion s.sp 480) 0 192
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.sp - 288#64 - 192#64, 192⟩ : Region) = ⟨s.sp - 480#64, 192⟩
    rw [BitVec.sub_sub]
    rfl
  have source : leftInput t = regionSlice (stackBuffer s) 224 32 := by
    unfold leftInput
    rw [addr.left]
    change (⟨(localsArea s).base + 32#64, 32⟩ : Region) = _
    unfold localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have sourceFit : (leftInput t).Valid := by
    rw [source]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 224 + 32 ≤ 480; decide)
  have sourceAlign : (leftInput t).base.toNat % 8 = 0 := by
    rw [source]
    change ((stackRegion (s.sp) 480).base + 224#64).toNat % 8 = 0
    have align := stackRegion_aligned (s.sp) 480 c.stackAlignment (by decide) c.stackAvailable
    rw [BitVec.toNat_add]
    change (((stackRegion (s.sp) 480).base.toNat + 224) % 2^64) % 8 = 0
    omega
  have dest : destination t = regionSlice (stackBuffer s) 256 32 := by
    unfold destination
    rw [addr.result]
    change (⟨(localsArea s).base + 64#64, 32⟩ : Region) = _
    unfold localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have destFit : (destination t).Valid := by
    rw [dest]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 256 + 32 ≤ 480; decide)
  have destAlign : (destination t).base.toNat % 8 = 0 := by
    rw [dest]
    change ((stackRegion (s.sp) 480).base + 256#64).toNat % 8 = 0
    have align := stackRegion_aligned (s.sp) 480 c.stackAlignment (by decide) c.stackAvailable
    rw [BitVec.toNat_add]
    change (((stackRegion (s.sp) 480).base.toNat + 256) % 2^64) % 8 = 0
    omega
  have config : Crypto.Secp256k1.ModPow.ARM64.constants t = modulusTable base := by unfold Crypto.Secp256k1.ModPow.ARM64.constants; rw [addr.table]; rfl
  have expArea : publicInput t = exponentTable base := by unfold publicInput; rw [addr.right]; rfl
  have sourceWithin : ∀ p, (leftInput t).Contains p → (stackBuffer s).Contains p := by
    rw [source]
    exact regionSlice_inside _ 224 32 c.stackRead.valid (by change 224 + 32 ≤ 480; decide)
  have destWithin : ∀ p, (destination t).Contains p → (stackBuffer s).Contains p := by
    rw [dest]
    exact regionSlice_inside _ 256 32 c.stackRead.valid (by change 256 + 32 ≤ 480; decide)
  have childStackWithin : ∀ p, (stack t).Contains p → (stackBuffer s).Contains p := by
    rw [childStack]
    exact regionSlice_inside _ 0 192 c.stackRead.valid (by change 0 + 192 ≤ 480; decide)
  have sd := regionSlices_disjoint (stackBuffer s) 224 32 256 32 c.stackRead.valid (by decide) (by change 256 + 32 ≤ 480; decide)
  rw [← source, ← dest] at sd
  have cs := regionSlices_disjoint (stackBuffer s) 0 192 224 32 c.stackRead.valid (by decide) (by change 224 + 32 ≤ 480; decide)
  rw [← childStack, ← source] at cs
  have cd := regionSlices_disjoint (stackBuffer s) 0 192 256 32 c.stackRead.valid (by decide) (by change 256 + 32 ≤ 480; decide)
  rw [← childStack, ← dest] at cd
  have frameEnd := frame_base_end (s.sp) 288 (by have := c.stackAvailable; omega)
  have framePerm := retains_readable path (stackBuffer s) c.stackRead
  have frameWrite := retains_writable path (stackBuffer s) c.stackWrite
  have publicPerm := retains_readable path (exponentTable base) c.exponent
  have constantsPerm := retains_readable path (modulusTable base) c.table
  refine ⟨{
    pc := entry.pc
    alive := entry.status.trans e.regs.live
    code := path.keeps_code (c.loaded _)
    child := path.keeps_code (c.loaded _)
    validCode := c.powerCodeValid
    validChild := c.multiplyCodeValid
    stackSize := by rw [sp]; have := c.stackAvailable; omega
    stackAlignment := by rw [sp]; have := c.stackAlignment; omega
    returnAlignment := ?_
    baseAlignment := sourceAlign
    exponentAlignment := expArea.symm ▸ c.exponentAlignment
    tableAlignment := config.symm ▸ c.constantsAlignment
    outputAlignment := destAlign
    baseValid := sourceFit
    exponentValid := expArea.symm ▸ c.exponent.valid
    tableValid := config.symm ▸ c.table.valid
    outputValid := destFit
    stackBase := cs
    stackExponent := disjoint_subsets c.stackExponent childStackWithin (fun _ h => expArea ▸ h)
    stackTable := disjoint_subsets c.stackTable childStackWithin (fun _ h => config ▸ h)
    stackOutput := cd
    stackCode := disjoint_subsets c.stackPowerCode childStackWithin (fun _ h => h)
    stackChild := disjoint_subsets c.stackMultiplyCode childStackWithin (fun _ h => h)
    outputBase := fun p hit => sd p ⟨hit.2, hit.1⟩
    outputExponent := disjoint_subsets c.stackExponent destWithin (fun _ h => expArea ▸ h)
    outputTable := disjoint_subsets c.stackTable destWithin (fun _ h => config ▸ h)
    outputCode := disjoint_subsets c.stackPowerCode destWithin (fun _ h => h)
    outputChild := disjoint_subsets c.stackMultiplyCode destWithin (fun _ h => h)
    stackRead := fun p h => framePerm.read p (childStackWithin p h)
    stackWrite := fun p h => frameWrite.write p (childStackWithin p h)
    baseRead := fun p h => framePerm.read p (sourceWithin p h)
    expRead := fun p h => publicPerm.read p (expArea ▸ h)
    tableRead := fun p h => constantsPerm.read p (config ▸ h)
    outputWrite := fun p h => frameWrite.write p (destWithin p h)
    modulo := by rw [mWord,iWord]; constructor <;> decide +kernel
    baseReduced := by rw [mWord, zWord]; exact val.leftBound
    tableOne := by rw [mWord]; exact val.unit }, mWord, zWord, expWord⟩
  · rw [entry.link, BitVec.toNat_add]
    have align := c.aligned
    have delta : (BitVec.ofNat 64 (linkOffset 4)).toNat % 4 = 0 := by decide +kernel
    omega

end Crypto.Secp256k1.LiftX.ARM64
