import Proofs.Secp256k1PointAffine.X86Invocation
import Proofs.P256PointLoad.X86Arithmetic
import Proofs.P256ModMul.X86Frame

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice frame_base_end disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (pushed_byte readLimbs write_bytes)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.P256.PointLoad.X86_64 (field_read_view)
open Crypto.Secp256k1.ModPow.X86_64 (stack destination input exponentInput constants returnSlot
  initialModulus initialBase initialExp initialInverse initialOne)

set_option maxRecDepth 19000
set_option maxHeartbeats 7500000

attribute [local irreducible] openFrame seedFrame powerEntry

def nestedStack (s : Cpu) := regionSlice (stackBuffer s) 0 208
def nestedLink (s : Cpu) := regionSlice (stackBuffer s) 208 8
def inverseArea (s : Cpu) := regionSlice (stackBuffer s) 216 32
def oneArea (s : Cpu) := regionSlice (stackBuffer s) 248 32
def savedArea (s : Cpu) := regionSlice (stackBuffer s) 312 24

theorem read_word_agree {m n : Mem} {area : Region} (valid : area.Valid)
    (same : ∀ p, area.Contains p → m.read p = n.read p) (off : Nat) (fits : off + 8 ≤ area.bytes) :
    m.readSize .q (area.base + BitVec.ofNat 64 off) = n.readSize .q (area.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  exact read_word_on valid (fun p hit => by simp [byteView, Arm64.Memory.ofFn, same p hit]) off fits

theorem native_read_view (m : Mem) (p : Val) :
    readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

theorem read_limbs_agree {m n : Mem} {area : Region} (valid : area.Valid)
    (same : ∀ p, area.Contains p → m.read p = n.read p) (off : Nat) (fits : off + 32 ≤ area.bytes) :
    readLimbs m (area.base + BitVec.ofNat 64 off) = readLimbs n (area.base + BitVec.ofNat 64 off) := by
  rw [native_read_view, native_read_view]
  exact read_limbs_on valid (fun p hit => by simp [byteView, Arm64.Memory.ofFn, same p hit]) off fits

theorem Invocation.entry_outside {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s)
    (opened : Opened s (openFrame s)) (seeded : Seeded (openFrame s) (seedFrame (openFrame s)))
    (entry : PowerEntry base (seedFrame (openFrame s)) (powerEntry s)) (p : Val)
    (outside : ¬(stackBuffer s).Contains p) : (powerEntry s).mem.read p = s.mem.read p := by
  have valid := c.stackRead.extent
  have closeOff (off bytes : Nat) (fits : off + bytes ≤ 336) :
      ¬(regionSlice (stackBuffer s) off bytes).Contains p :=
    fun hit => outside (regionSlice_inside _ _ _ valid fits _ hit)
  have saveBase : (savedArea s).base = savedBase s := by
    unfold savedArea stackBuffer savedBase
    rw [stackRegion_slice _ _ _ _ (by decide)]
  have rawBase : (oneArea s).base = (openFrame s).regs.get .rsp + 32#64 := by
    rw [opened.stack]
    unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.regs.get .rsp - 88#64 = s.regs.get .rsp - 120#64 + 32#64
    bv_omega
  have linkBase : (nestedLink s).base = (seedFrame (openFrame s)).regs.get .rsp - 8#64 := by
    rw [seeded.registers, opened.stack]
    unfold nestedLink stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change s.regs.get .rsp - 128#64 = s.regs.get .rsp - 120#64 - 8#64
    rw [BitVec.sub_sub]
    rfl
  have saveFit : (savedArea s).Valid := regionSlice_valid _ _ _ valid (by change 312 + 24 ≤ 336; decide)
  have rawFit : (oneArea s).Valid := regionSlice_valid _ _ _ valid (by change 248 + 32 ≤ 336; decide)
  have linkFit : (nestedLink s).Valid := regionSlice_valid _ _ _ valid (by change 208 + 8 ≤ 336; decide)
  have saved := caller_outside_delta _ saveFit p (closeOff 312 24 (by decide))
  have raw := caller_outside_delta _ rawFit p (closeOff 248 32 (by decide))
  have link := caller_outside_delta _ linkFit p (closeOff 208 8 (by decide))
  rw [saveBase] at saved
  rw [rawBase] at raw
  rw [linkBase] at link
  have throughLink : (powerEntry s).mem.read p = (seedFrame (openFrame s)).mem.read p := by
    rw [entry.memory, ← byteView_read, byteView_write64]
    have cell := write64_cells_outside (byteView (seedFrame (openFrame s)).mem)
      ((seedFrame (openFrame s)).regs.get .rsp - 8#64) p (base + 79#64) link
    rw [read8_of_cell p cell, byteView_read]
  have throughSeed : (seedFrame (openFrame s)).mem.read p = (openFrame s).mem.read p := by
    rw [seeded.memory, ← byteView_read, write_bytes]
    have cell := writeWords_outside (byteView (openFrame s).mem) ((openFrame s).regs.get .rsp + 32#64)
      (Crypto.Kzg.FrMul.X86_64.outputWord ordinaryOne) 4 p raw
    rw [read8_of_cell p cell, byteView_read]
  exact throughLink.trans (throughSeed.trans (by rw [opened.memory]; exact frame_saved_outside s p saved))

theorem Invocation.power_ready {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) {trace}
    (run : LinkedReplay (family base) a s trace (powerEntry s))
    (opened : Opened s (openFrame s)) (seeded : Seeded (openFrame s) (seedFrame (openFrame s)))
    (entry : PowerEntry base (seedFrame (openFrame s)) (powerEntry s)) :
    PowerReady base (powerEntry s) a ∧ initialModulus (powerEntry s) = prime ∧
      initialBase (powerEntry s) = (readLimbs s.mem (zArea s).base).value ∧
      initialExp (powerEntry s) = exponent := by
  let t := powerEntry s
  have sp : t.regs.get .rsp = s.regs.get .rsp - 128#64 := by
    rw [entry.stack, seeded.registers, opened.stack, BitVec.sub_sub]
    rfl
  have childStack : stack t = nestedStack s := by
    change stackRegion (t.regs.get .rsp) 208 = regionSlice (stackRegion (s.regs.get .rsp) 336) 0 208
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.regs.get .rsp - 128#64 - 208#64, 208⟩ : Region) = ⟨s.regs.get .rsp - 336#64, 208⟩
    rw [BitVec.sub_sub]
    rfl
  have link : returnSlot t = nestedLink s := by
    unfold returnSlot nestedLink stackBuffer
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
  have dest : destination t = inverseArea s := by
    unfold destination inverseArea stackBuffer
    rw [entry.output, seeded.registers, opened.stack, stackRegion_slice _ _ _ _ (by decide)]
  have source : Crypto.Secp256k1.ModPow.X86_64.input t = zArea s := by
    unfold Crypto.Secp256k1.ModPow.X86_64.input zArea regionSlice
    rw [entry.input, seeded.registers, opened.input]
    rfl
  have pool : constants t = modulusTable base := by
    unfold constants modulusTable
    rw [entry.pool, seeded.registers, opened.pool, c.pc]
  have pub : exponentInput t = exponentTable base := by
    unfold exponentInput exponentTable
    rw [entry.exponent]
  have memory (r : Region) (apart : (stackBuffer s).Disjoint r) : ∀ p, r.Contains p → t.mem.read p = s.mem.read p :=
    fun p hit => c.entry_outside opened seeded entry p (fun frame => apart p ⟨frame, hit⟩)
  have sourceFit : (zArea s).Valid := regionSlice_valid _ _ _ c.input.extent (by change 64 + 32 ≤ 96; decide)
  have zInside : ∀ p, (zArea s).Contains p → (inputBuffer s).Contains p := regionSlice_inside (inputBuffer s) 64 32 c.input.extent (by change 64 + 32 ≤ 96; decide)
  have childInside : ∀ p, (nestedStack s).Contains p → (stackBuffer s).Contains p := regionSlice_inside (stackBuffer s) 0 208 c.stackRead.extent (by change 0 + 208 ≤ 336; decide)
  have inverseInside : ∀ p, (inverseArea s).Contains p → (stackBuffer s).Contains p := regionSlice_inside (stackBuffer s) 216 32 c.stackRead.extent (by change 216 + 32 ≤ 336; decide)
  have linkInside : ∀ p, (nestedLink s).Contains p → (stackBuffer s).Contains p := regionSlice_inside (stackBuffer s) 208 8 c.stackRead.extent (by change 208 + 8 ≤ 336; decide)
  have mWord : initialModulus t = prime := by
    change (readLimbs t.mem (constants t).base).value = _
    rw [pool]
    have val := read_limbs_agree c.table.extent (memory _ c.stackTable) 0 (by change 0 + 32 ≤ 104; decide)
    exact (congrArg _ (by simpa using val)).trans c.primeWord
  have iWord : initialInverse t = 0xd838091dd2253531 := by
    change (t.mem.readSize .q ((constants t).base + 32#64)).toNat = _
    rw [pool]
    exact (congrArg BitVec.toNat (read_word_agree c.table.extent (memory _ c.stackTable) 32
      (by change 32 + 8 ≤ 104; decide))).trans c.inverseWord
  have zWord : initialBase t = (readLimbs s.mem (zArea s).base).value := by
    change (readLimbs t.mem (Crypto.Secp256k1.ModPow.X86_64.input t).base).value = _
    rw [source]
    exact congrArg _ (read_limbs_agree c.input.extent (memory _ c.stackInput) 64 (by change 64 + 32 ≤ 96; decide))
  have eWord : initialExp t = exponent := by
    change (readLimbs t.mem (exponentInput t).base).value = _
    rw [pub]
    have val := read_limbs_agree c.exp.extent (memory _ c.stackExponent) 0 (by change 0 + 32 ≤ 32; decide)
    exact (congrArg _ (by simpa using val)).trans c.exponentWord
  have frameEnd := frame_base_end (s.regs.get .rsp) 128 (by have := c.stackAvailable; omega)
  refine ⟨{
    pc := entry.pc
    live := entry.live
    code := run.keeps_code (c.access (.leaf .power)) (c.code (.leaf .power))
    child := run.keeps_code (c.access (.leaf .multiply)) (c.code (.leaf .multiply))
    codeValid := c.powerCodeValid
    childValid := c.multiplyCodeValid
    codeAccess := c.access (.leaf .power)
    childAccess := c.access (.leaf .multiply)
    available := by rw [sp]; have := c.stackAvailable; omega
    stackAlignment := by rw [sp]; have := c.stackAlignment; omega
    source := ⟨source.symm ▸ sourceFit, fun p hit => c.input.read p (zInside p (source ▸ hit))⟩
    exponent := pub.symm ▸ c.exp
    config := pool.symm ▸ c.table
    result := ⟨?_, fun p hit => c.stackWrite.write p (inverseInside p (dest ▸ hit))⟩
    link := ⟨?_, fun p hit => c.stackRead.read p (linkInside p (link ▸ hit))⟩
    frameRead := fun p hit => c.stackRead.read p (childInside p (childStack ▸ hit))
    frameWrite := fun p hit => c.stackWrite.write p (childInside p (childStack ▸ hit))
    frameInput := disjoint_subsets c.stackInput (fun p hit => childInside p (childStack ▸ hit))
      (fun p hit => zInside p (source ▸ hit))
    frameExponent := disjoint_subsets c.stackExponent (fun p hit => childInside p (childStack ▸ hit)) (fun _ hit => pub ▸ hit)
    frameTable := disjoint_subsets c.stackTable (fun p hit => childInside p (childStack ▸ hit)) (fun _ hit => pool ▸ hit)
    frameResult := ?_
    frameLink := ?_
    resultInput := disjoint_subsets c.stackInput (fun p hit => inverseInside p (dest ▸ hit))
      (fun p hit => zInside p (source ▸ hit))
    resultExp := disjoint_subsets c.stackExponent (fun p hit => inverseInside p (dest ▸ hit)) (fun _ hit => pub ▸ hit)
    resultTable := disjoint_subsets c.stackTable (fun p hit => inverseInside p (dest ▸ hit)) (fun _ hit => pool ▸ hit)
    resultLink := ?_
    returnCanonical := ?_
    modulo := by rw [mWord, iWord]; constructor <;> decide +kernel
    reduced := by rw [mWord, zWord]; exact c.canonical 2
    one := ?_ }, mWord, zWord, eWord⟩
  · rw [dest]; exact regionSlice_valid _ _ _ c.stackRead.extent (by change 216 + 32 ≤ 336; decide)
  · rw [link]; exact regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 8 ≤ 336; decide)
  · rw [childStack, dest]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by change 216 + 32 ≤ 336; decide)
  · rw [childStack, link]
    exact regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by change 208 + 8 ≤ 336; decide)
  · rw [dest, link]
    intro p hit
    exact regionSlices_disjoint (stackBuffer s) 208 8 216 32 c.stackRead.extent (by decide)
      (by change 216 + 32 ≤ 336; decide) p ⟨hit.2, hit.1⟩
  · change X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
    rw [entry.link]
    exact c.powerReturnCanonical
  · change (readLimbs t.mem ((constants t).base + 40#64)).value = _
    rw [pool, mWord]
    exact (congrArg _ (read_limbs_agree c.table.extent (memory _ c.stackTable) 40
      (by change 40 + 32 ≤ 104; decide))).trans c.oneWord

end Crypto.Secp256k1.PointAffine.X86_64
