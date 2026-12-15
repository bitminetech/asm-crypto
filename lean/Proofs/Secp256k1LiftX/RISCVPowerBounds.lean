import Proofs.Secp256k1LiftX.RISCVValues
import Proofs.Secp256k1LiftX.RISCVPowerInvocation

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  disjoint_subsets stackRegion stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.Secp256k1.ModPow.RISCV64 (codeRegion stack configuration destination exponentInput initialModulus initialInverse
  initialBase initialExponent initialOne)

open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (Replay)

theorem retain_read {base : Addr} {s t : CPU} {events} (run : Replay (imagesAt base) s events t)
    {r : Region} (h : Crypto.Secp256k1.ModPow.RISCV64.Readable s.mem r) :
    Crypto.Secp256k1.ModPow.RISCV64.Readable t.mem r := by
  refine ⟨h.extent, h.aligned, fun p hit => ?_⟩
  have a : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.bytes p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using run.keeps_access _ a

theorem retain_write {base : Addr} {s t : CPU} {events} (run : Replay (imagesAt base) s events t)
    {r : Region} (h : Crypto.Secp256k1.ModPow.RISCV64.Writable s.mem r) :
    Crypto.Secp256k1.ModPow.RISCV64.Writable t.mem r := by
  refine ⟨h.extent, h.aligned, fun p hit => ?_⟩
  have a : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.bytes p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using run.keeps_access _ a

theorem Invocation.power_ready {base : BitVec 64} {s : CPU} (c : Invocation base s) {u t : CPU} {trace}
    (path : Replay (imagesAt base) s trace t)
    (e : Engine base s u (before (keyX s) 4))
    (site : u.pc = base + BitVec.ofNat 64 (argumentOffset 4))
    (entry : EnteredCall 4 base u t) :
    PowerReady base t ∧ initialModulus t = prime ∧
      initialBase t = left (keyX s) 4 ∧ initialExponent t = LiftX.exponent := by
  have addr := e.regs.addresses 4 site entry
  have val := addr.values (c.prepared e entry)
  have mWord : initialModulus t = prime := val.modulus
  have iWord : initialInverse t = 0xd838091dd2253531 := val.inverse
  have zWord : initialBase t = left (keyX s) 4 := val.leftWord
  have expWord : initialExponent t = LiftX.exponent := val.rightWord
  have sp : t.reg 2 = s.reg 2 - 304#64 := by
    rw [entry.stack,e.regs.stack,locals_base]
  have childStack : stack t = regionSlice (stackBuffer s) 0 240 := by
    change stackRegion (t.reg 2) 240 = regionSlice (stackRegion (s.reg 2) 544) 0 240
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2 - 304#64 - 240#64, 240⟩ : Region) = ⟨s.reg 2 - 544#64, 240⟩
    rw [BitVec.sub_sub]
    rfl
  have source : Crypto.Secp256k1.ModPow.RISCV64.input t = regionSlice (stackBuffer s) 272 32 := by
    unfold Crypto.Secp256k1.ModPow.RISCV64.input
    rw [addr.left]
    change (⟨(localsArea s).base + 32#64, 32⟩ : Region) = _
    unfold localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have sourceFit : (Crypto.Secp256k1.ModPow.RISCV64.input t).Valid := by
    rw [source]
    exact regionSlice_valid _ _ _ c.stackRead.extent (by change 272 + 32 ≤ 544; decide)
  have sourceAlign : (Crypto.Secp256k1.ModPow.RISCV64.input t).base.toNat % 8 = 0 := by
    rw [source]
    change ((stackRegion (s.reg 2) 544).base + 272#64).toNat % 8 = 0
    have align := stackRegion_aligned (s.reg 2) 544 c.stackAligned (by decide) c.stackAvailable
    rw [BitVec.toNat_add]
    change (((stackRegion (s.reg 2) 544).base.toNat + 272) % 2^64) % 8 = 0
    omega
  have dest : destination t = regionSlice (stackBuffer s) 304 32 := by
    unfold destination
    rw [addr.result]
    change (⟨(localsArea s).base + 64#64, 32⟩ : Region) = _
    unfold localsArea regionSlice
    rw [BitVec.add_assoc]
    rfl
  have destFit : (destination t).Valid := by
    rw [dest]
    exact regionSlice_valid _ _ _ c.stackRead.extent (by change 304 + 32 ≤ 544; decide)
  have destAlign : (destination t).base.toNat % 8 = 0 := by
    rw [dest]
    change ((stackRegion (s.reg 2) 544).base + 304#64).toNat % 8 = 0
    have align := stackRegion_aligned (s.reg 2) 544 c.stackAligned (by decide) c.stackAvailable
    rw [BitVec.toNat_add]
    change (((stackRegion (s.reg 2) 544).base.toNat + 304) % 2^64) % 8 = 0
    omega
  have config : configuration t = modulusTable base := by unfold configuration; rw [addr.table]; rfl
  have expArea : exponentInput t = exponentTable base := by unfold exponentInput; rw [addr.right]; rfl
  have sourceWithin : ∀ p, (Crypto.Secp256k1.ModPow.RISCV64.input t).Contains p → (stackBuffer s).Contains p := by
    rw [source]
    exact regionSlice_inside _ 272 32 c.stackRead.extent (by change 272 + 32 ≤ 544; decide)
  have destWithin : ∀ p, (destination t).Contains p → (stackBuffer s).Contains p := by
    rw [dest]
    exact regionSlice_inside _ 304 32 c.stackRead.extent (by change 304 + 32 ≤ 544; decide)
  have childStackWithin : ∀ p, (stack t).Contains p → (stackBuffer s).Contains p := by
    rw [childStack]
    exact regionSlice_inside _ 0 240 c.stackRead.extent (by change 0 + 240 ≤ 544; decide)
  have sd := regionSlices_disjoint (stackBuffer s) 272 32 304 32 c.stackRead.extent (by decide) (by change 304 + 32 ≤ 544; decide)
  rw [← source, ← dest] at sd
  have cs := regionSlices_disjoint (stackBuffer s) 0 240 272 32 c.stackRead.extent (by decide) (by change 272 + 32 ≤ 544; decide)
  rw [← childStack, ← source] at cs
  have cd := regionSlices_disjoint (stackBuffer s) 0 240 304 32 c.stackRead.extent (by decide) (by change 304 + 32 ≤ 544; decide)
  rw [← childStack, ← dest] at cd
  have frameEnd := frame_base_end (s.reg 2) 304 (by have := c.stackAvailable; omega)
  have spAligned : (t.reg 2).toNat % 16 = 0 := by
    rw [sp]
    exact stackRegion_aligned (s.reg 2) 304 c.stackAligned (by decide) (by have := c.stackAvailable; omega)
  have reads := retain_read path c.stackRead
  have writes := retain_write path c.stackWrite
  have cfg := retain_read path c.table
  have exp := retain_read path c.exp
  have allCode := path.keeps_code c.code
  refine ⟨{
    pc := entry.pc
    code := by
      constructor
      · intro r; cases r
        · exact allCode.bytes .power
        · exact allCode.bytes (.field .mul)
      · intro r; cases r
        · exact allCode.readOnly .power
        · exact allCode.readOnly (.field .mul)
    codeExtent := c.codeExtent
    codeAligned := c.codeAligned
    codeExecutable := fun r => by
      have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions (·.x)
        (codeRegion (powerBase base) r).base (codeRegion (powerBase base) r).bytes
      simpa only [Arm64.Memory.canExec, same] using c.codeExec r
    stackAvailable := by rw [sp]; have := c.stackAvailable; omega
    stackAligned := spAligned
    returnAligned := ?_
    source := ⟨sourceFit, sourceAlign, fun p hit => reads.bytes p (sourceWithin p hit)⟩
    exponent := expArea.symm ▸ exp
    table := config.symm ▸ cfg
    target := ⟨destFit, destAlign, fun p hit => writes.bytes p (destWithin p hit)⟩
    stackRead := fun p hit => reads.bytes p (childStackWithin p hit)
    stackWrite := fun p hit => writes.bytes p (childStackWithin p hit)
    targetInput := fun p hit => sd p ⟨hit.2, hit.1⟩
    targetExp := disjoint_subsets c.stackExponent destWithin (fun _ hit => expArea ▸ hit)
    targetConfig := disjoint_subsets c.stackTable destWithin (fun _ hit => config ▸ hit)
    stackInput := cs
    stackExponent := disjoint_subsets c.stackExponent childStackWithin (fun _ hit => expArea ▸ hit)
    stackConfig := disjoint_subsets c.stackTable childStackWithin (fun _ hit => config ▸ hit)
    stackTarget := cd
    modulo := by rw [mWord, iWord]; constructor <;> decide +kernel
    reduced := by rw [mWord, zWord]; exact val.leftBound
    one := by rw [mWord]; exact val.unit }, mWord, zWord, expWord⟩
  · rw [entry.link, BitVec.toNat_add]
    have align := c.aligned
    have delta : (BitVec.ofNat 64 (linkOffset 4)).toNat % 2 = 0 := by decide +kernel
    omega

end Crypto.Secp256k1.LiftX.RISCV64
