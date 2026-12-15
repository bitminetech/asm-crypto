import Proofs.Secp256k1PointAffine.RISCVInvocation
import Proofs.P256PointLoad.Constants

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  disjoint_subsets stackRegion stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (codeRegion stack configuration destination exponentInput initialModulus initialInverse
  initialBase initialExponent initialOne)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

attribute [local irreducible] openFrame seedFrame powerEntry

def inverseArea (s : CPU) := regionSlice (stackBuffer s) 240 32
def oneArea (s : CPU) := regionSlice (stackBuffer s) 272 32
def savedArea (s : CPU) := regionSlice (stackBuffer s) 336 56
def nestedStack (s : CPU) := regionSlice (stackBuffer s) 0 240

theorem Invocation.entry_outside {base : Addr} {s : CPU} (c : Invocation base s)
    (opened : Opened s (openFrame s)) (seeded : Seeded (openFrame s) (seedFrame (openFrame s)))
    (entry : PowerEntry base (seedFrame (openFrame s)) (powerEntry s)) (p : Addr)
    (outside : ¬(stackBuffer s).Contains p) : (powerEntry s).mem.cells p = s.mem.cells p := by
  have saved : (savedArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 336 + 56 ≤ 400; decide)
  have raw : (oneArea s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.extent (by change 272 + 32 ≤ 400; decide)
  have beforeSaved : ¬(savedArea s).Contains p :=
    fun h => outside (regionSlice_inside _ _ _ c.stackRead.extent (by change 336 + 56 ≤ 400; decide) p h)
  have beforeRaw : ¬(oneArea s).Contains p :=
    fun h => outside (regionSlice_inside _ _ _ c.stackRead.extent (by change 272 + 32 ≤ 400; decide) p h)
  have savedBase : (savedArea s).base = savedBase s := by
    unfold savedArea stackBuffer Crypto.Secp256k1.PointAffine.RISCV64.savedBase
    rw [stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have rawBase : (oneArea s).base = (openFrame s).reg 2 + 32#64 := by
    rw [opened.stack]
    unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.reg 2 - 128#64 = s.reg 2 - 160#64 + 32#64
    bv_omega
  have savedDelta := caller_outside_delta _ saved p beforeSaved
  have rawDelta := caller_outside_delta _ raw p beforeRaw
  rw [savedBase] at savedDelta
  rw [rawBase] at rawDelta
  rw [entry.mem, seeded.memory, opened.memory]
  exact (writeWords_outside _ _ _ 4 _ rawDelta).trans (writeWords_outside _ _ _ 7 _ savedDelta)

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

theorem Invocation.power_ready {base : Addr} {s : CPU} (c : Invocation base s) {trace}
    (path : Replay (imagesAt base) s trace (powerEntry s))
    (opened : Opened s (openFrame s)) (seeded : Seeded (openFrame s) (seedFrame (openFrame s)))
    (entry : PowerEntry base (seedFrame (openFrame s)) (powerEntry s)) :
    PowerReady base (powerEntry s) ∧ initialModulus (powerEntry s) = prime ∧
      initialBase (powerEntry s) = (readLimbs s.mem (zArea s).base).value ∧ initialExponent (powerEntry s) = exponent := by
  let t := powerEntry s
  have sp : t.reg 2 = s.reg 2 - 160#64 := entry.stack.trans (seeded.stack.trans opened.stack)
  have childStack : stack t = nestedStack s := by
    change stackRegion (t.reg 2) 240 = regionSlice (stackRegion (s.reg 2) 400) 0 240
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2 - 160#64 - 240#64, 240⟩ : Region) = ⟨s.reg 2 - 400#64, 240⟩
    rw [BitVec.sub_sub]
    rfl
  have dest : destination t = inverseArea s := by
    unfold destination inverseArea stackBuffer
    rw [entry.output, seeded.stack, opened.stack, stackRegion_slice _ _ _ _ (by decide)]
  have source : Crypto.Secp256k1.ModPow.RISCV64.input t = zArea s := by
    unfold Crypto.Secp256k1.ModPow.RISCV64.input zArea regionSlice
    rw [entry.input, seeded.input, opened.input]
    rfl
  have config : configuration t = modulusTable base := by
    unfold configuration modulusTable
    rw [entry.pool, seeded.pool, opened.pool, c.pc]
  have expArea : exponentInput t = exponentTable base := by
    unfold exponentInput exponentTable
    rw [entry.exponent]
  have childWithin : ∀ p, (stack t).Contains p → (stackBuffer s).Contains p := by
    rw [childStack]; exact regionSlice_inside _ _ _ c.stackRead.extent (by change 0 + 240 ≤ 400; decide)
  have destWithin : ∀ p, (destination t).Contains p → (stackBuffer s).Contains p := by
    rw [dest]; exact regionSlice_inside _ _ _ c.stackRead.extent (by change 240 + 32 ≤ 400; decide)
  have inputWithin : ∀ p, (Crypto.Secp256k1.ModPow.RISCV64.input t).Contains p → (inputBuffer s).Contains p := by
    rw [source]; exact regionSlice_inside _ _ _ c.input.extent (by change 64 + 32 ≤ 96; decide)
  have sourceFit : (Crypto.Secp256k1.ModPow.RISCV64.input t).Valid := by
    rw [source]; exact regionSlice_valid _ _ _ c.input.extent (by change 64 + 32 ≤ 96; decide)
  have memory (r : Region) (apart : (stackBuffer s).Disjoint r) : ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p :=
    fun p hit => c.entry_outside opened seeded entry p (fun frame => apart p ⟨frame, hit⟩)
  have mWord : initialModulus t = prime := by
    change (readLimbs t.mem (configuration t).base).value = _
    rw [config]
    have val := read_limbs_on c.table.extent (memory _ c.stackTable) 0 (by change 0 + 32 ≤ 104; decide)
    exact (congrArg _ (by simpa using val)).trans c.primeWord
  have iWord : initialInverse t = 0xd838091dd2253531 := by
    change (t.mem.read64 ((configuration t).base + 32#64)).toNat = _
    rw [config]
    exact (congrArg BitVec.toNat (read_word_on c.table.extent (memory _ c.stackTable) 32
      (by change 32 + 8 ≤ 104; decide))).trans c.inverseWord
  have zWord : initialBase t = (readLimbs s.mem (zArea s).base).value := by
    change (readLimbs t.mem (Crypto.Secp256k1.ModPow.RISCV64.input t).base).value = _
    rw [source]
    exact congrArg _ (read_limbs_on c.input.extent (memory _ c.stackInput) 64 (by change 64 + 32 ≤ 96; decide))
  have expWord : initialExponent t = exponent := by
    change (readLimbs t.mem (exponentInput t).base).value = _
    rw [expArea]
    have val := read_limbs_on c.exp.extent (memory _ c.stackExponent) 0 (by change 0 + 32 ≤ 32; decide)
    exact (congrArg _ (by simpa using val)).trans c.exponentWord
  have frameEnd := frame_base_end (s.reg 2) 160 (by have := c.stackAvailable; omega)
  have spAligned : (t.reg 2).toNat % 16 = 0 := by
    rw [sp]
    exact stackRegion_aligned (s.reg 2) 160 c.stackAligned (by decide) (by have := c.stackAvailable; omega)
  have reads := retain_read path c.stackRead
  have writes := retain_write path c.stackWrite
  have args := retain_read path c.input
  have cfg := retain_read path c.table
  have exp := retain_read path c.exp
  have allCode := path.keeps_code c.code
  refine ⟨{
    pc := entry.pc
    code := ⟨fun r => allCode.bytes (.leaf r), fun r => allCode.readOnly (.leaf r)⟩
    codeExtent := c.codeExtent
    codeAligned := c.codeAligned
    codeExecutable := fun r => by
      have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions (·.x)
        (codeRegion (powerBase base) r).base (codeRegion (powerBase base) r).bytes
      simpa only [Arm64.Memory.canExec, same] using c.codeExec r
    stackAvailable := by rw [sp]; have := c.stackAvailable; omega
    stackAligned := spAligned
    returnAligned := ?_
    source := ⟨sourceFit, ?_, fun p hit => args.bytes p (inputWithin p hit)⟩
    exponent := expArea.symm ▸ exp
    table := config.symm ▸ cfg
    target := ⟨?_, ?_, fun p hit => writes.bytes p (destWithin p hit)⟩
    stackRead := fun p hit => reads.bytes p (childWithin p hit)
    stackWrite := fun p hit => writes.bytes p (childWithin p hit)
    targetInput := disjoint_subsets c.stackInput destWithin inputWithin
    targetExp := disjoint_subsets c.stackExponent destWithin (fun _ hit => expArea ▸ hit)
    targetConfig := disjoint_subsets c.stackTable destWithin (fun _ hit => config ▸ hit)
    stackInput := disjoint_subsets c.stackInput childWithin inputWithin
    stackExponent := disjoint_subsets c.stackExponent childWithin (fun _ hit => expArea ▸ hit)
    stackConfig := disjoint_subsets c.stackTable childWithin (fun _ hit => config ▸ hit)
    stackTarget := ?_
    modulo := by rw [mWord, iWord]; constructor <;> decide +kernel
    reduced := by rw [mWord, zWord]; exact c.canonical 2
    one := ?_ }, mWord, zWord, expWord⟩
  · rw [entry.link, BitVec.toNat_add]
    have align := c.wrapperExec.align
    change (base.toNat + 58) % 2^64 % 2 = 0
    omega
  · rw [source]
    exact aligned_add _ (64#64) c.input.aligned (by decide)
  · rw [dest]; exact regionSlice_valid _ _ _ c.stackRead.extent (by change 240 + 32 ≤ 400; decide)
  · change (t.reg 13).toNat % 8 = 0
    rw [entry.output, ← entry.stack]
    change (t.reg 2).toNat % 8 = 0
    omega
  · rw [childStack, dest]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by change 240 + 32 ≤ 400; decide)
  · change (readLimbs t.mem ((configuration t).base + 40#64)).value = _
    rw [config, mWord]
    exact (congrArg _ (read_limbs_on c.table.extent (memory _ c.stackTable) 40 (by change 40 + 32 ≤ 104; decide))).trans c.oneWord

end Crypto.Secp256k1.PointAffine.RISCV64
