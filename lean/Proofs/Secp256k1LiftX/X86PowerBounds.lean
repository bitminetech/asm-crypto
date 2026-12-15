import Proofs.Secp256k1LiftX.X86Values
import Proofs.Secp256k1LiftX.X86PowerInvocation

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice frame_base_end disjoint_subsets)
open Crypto.Secp256k1.ModPow.X86_64 (stack destination input exponentInput constants
  initialModulus initialBase initialExp initialInverse initialOne)

open Crypto.X86_64.Linked (LinkedReplay)

theorem Invocation.power_ready {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u t : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace t)
    (e : Engine base s u (before (keyX s) 4))
    (site : u.rip = base + BitVec.ofNat 64 (argumentOffset 4))
    (entry : EnteredCall 4 base u t) :
    PowerReady base t a ∧ initialModulus t = prime ∧
      initialBase t = left (keyX s) 4 ∧ initialExp t = LiftX.exponent := by
  have addr := e.regs.addresses 4 site entry
  have val := addr.values (c.prepared e entry)
  have mWord : initialModulus t = prime := val.modulus
  have iWord : initialInverse t = 0xd838091dd2253531 := val.inverse
  have zWord : initialBase t = left (keyX s) 4 := val.leftWord
  have expWord : initialExp t = LiftX.exponent := val.rightWord
  have sp : t.regs.get .rsp = s.regs.get .rsp - 256#64 := by
    rw [entry.stack,e.regs.stack,locals_base,BitVec.sub_sub]
    rfl
  have childStack : stack t = regionSlice (stackBuffer s) 0 208 := by
    change stackRegion (t.regs.get .rsp) 208 = regionSlice (stackRegion (s.regs.get .rsp) 464) 0 208
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.regs.get .rsp - 256#64 - 208#64, 208⟩ : Region) = ⟨s.regs.get .rsp - 464#64, 208⟩
    rw [BitVec.sub_sub]
    rfl
  have link : Crypto.Secp256k1.ModPow.X86_64.returnSlot t = regionSlice (stackBuffer s) 208 8 := by
    unfold Crypto.Secp256k1.ModPow.X86_64.returnSlot stackBuffer
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
  have source : Crypto.Secp256k1.ModPow.X86_64.input t = regionSlice (stackBuffer s) 248 32 := by
    unfold Crypto.Secp256k1.ModPow.X86_64.input
    rw [addr.left]
    change (⟨(localsArea s).base + 32#64, 32⟩ : Region) = _
    unfold localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have sourceFit : (Crypto.Secp256k1.ModPow.X86_64.input t).Valid := by
    rw [source]
    exact regionSlice_valid _ _ _ c.stackRead.extent (by change 248 + 32 ≤ 464; decide)
  have dest : destination t = regionSlice (stackBuffer s) 280 32 := by
    unfold destination
    rw [addr.result]
    change (⟨(localsArea s).base + 64#64, 32⟩ : Region) = _
    unfold localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have destFit : (destination t).Valid := by
    rw [dest]
    exact regionSlice_valid _ _ _ c.stackRead.extent (by change 280 + 32 ≤ 464; decide)
  have config : Crypto.Secp256k1.ModPow.X86_64.constants t = modulusTable base := by unfold Crypto.Secp256k1.ModPow.X86_64.constants; rw [addr.table]; rfl
  have expArea : exponentInput t = exponentTable base := by unfold exponentInput; rw [addr.right]; rfl
  have sourceWithin : ∀ p, (Crypto.Secp256k1.ModPow.X86_64.input t).Contains p → (stackBuffer s).Contains p := by
    rw [source]
    exact regionSlice_inside _ 248 32 c.stackRead.extent (by change 248 + 32 ≤ 464; decide)
  have destWithin : ∀ p, (destination t).Contains p → (stackBuffer s).Contains p := by
    rw [dest]
    exact regionSlice_inside _ 280 32 c.stackRead.extent (by change 280 + 32 ≤ 464; decide)
  have childStackWithin : ∀ p, (stack t).Contains p → (stackBuffer s).Contains p := by
    rw [childStack]
    exact regionSlice_inside _ 0 208 c.stackRead.extent (by change 0 + 208 ≤ 464; decide)
  have linkWithin : ∀ p, (Crypto.Secp256k1.ModPow.X86_64.returnSlot t).Contains p → (stackBuffer s).Contains p := by
    rw [link]
    exact regionSlice_inside _ 208 8 c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
  have sd := regionSlices_disjoint (stackBuffer s) 248 32 280 32 c.stackRead.extent (by decide) (by change 280 + 32 ≤ 464; decide)
  rw [← source, ← dest] at sd
  have cs := regionSlices_disjoint (stackBuffer s) 0 208 248 32 c.stackRead.extent (by decide) (by change 248 + 32 ≤ 464; decide)
  rw [← childStack, ← source] at cs
  have cd := regionSlices_disjoint (stackBuffer s) 0 208 280 32 c.stackRead.extent (by decide) (by change 280 + 32 ≤ 464; decide)
  rw [← childStack, ← dest] at cd
  have cl := regionSlices_disjoint (stackBuffer s) 0 208 208 8 c.stackRead.extent (by decide) (by change 208 + 8 ≤ 464; decide)
  rw [← childStack, ← link] at cl
  have ld := regionSlices_disjoint (stackBuffer s) 208 8 280 32 c.stackRead.extent (by decide) (by change 280 + 32 ≤ 464; decide)
  rw [← link, ← dest] at ld
  have frameEnd := frame_base_end (s.regs.get .rsp) 256 (by have := c.stackAvailable; omega)
  refine ⟨{
    pc := entry.pc
    live := entry.live
    code := path.keeps_code (c.access (.power)) (c.code (.power))
    child := path.keeps_code (c.access (.field .mul)) (c.code (.field .mul))
    codeValid := c.powerCodeValid
    childValid := c.multiplyCodeValid
    codeAccess := c.access (.power)
    childAccess := c.access (.field .mul)
    available := by rw [sp]; have := c.stackAvailable; omega
    stackAlignment := by rw [sp]; have := c.stackAlignment; omega
    source := ⟨sourceFit, fun p hit => c.stackRead.read p (sourceWithin p hit)⟩
    exponent := expArea.symm ▸ c.exp
    config := config.symm ▸ c.table
    result := ⟨destFit, fun p hit => c.stackWrite.write p (destWithin p hit)⟩
    link := ⟨?_, fun p hit => c.stackRead.read p (linkWithin p hit)⟩
    frameRead := fun p hit => c.stackRead.read p (childStackWithin p hit)
    frameWrite := fun p hit => c.stackWrite.write p (childStackWithin p hit)
    frameInput := cs
    frameExponent := disjoint_subsets c.stackExponent childStackWithin (fun _ hit => expArea ▸ hit)
    frameTable := disjoint_subsets c.stackTable childStackWithin (fun _ hit => config ▸ hit)
    frameResult := cd
    frameLink := cl
    resultInput := fun p hit => sd p ⟨hit.2, hit.1⟩
    resultExp := disjoint_subsets c.stackExponent destWithin (fun _ hit => expArea ▸ hit)
    resultTable := disjoint_subsets c.stackTable destWithin (fun _ hit => config ▸ hit)
    resultLink := fun p hit => ld p ⟨hit.2, hit.1⟩
    returnCanonical := ?_
    modulo := by rw [mWord, iWord]; constructor <;> decide +kernel
    reduced := by rw [mWord, zWord]; exact val.leftBound
    one := by rw [mWord]; exact val.unit }, mWord, zWord, expWord⟩
  · rw [link]; exact regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
  · change X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [entry.link]
    exact c.callReturn 4

end Crypto.Secp256k1.LiftX.X86_64
