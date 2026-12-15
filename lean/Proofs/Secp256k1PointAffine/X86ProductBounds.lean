import Proofs.Secp256k1PointAffine.X86ThroughPower
import Proofs.Secp256k1PointAffine.X86ThreeProducts

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion_slice)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def decodedArea (s : Cpu) := regionSlice (stackBuffer s) 280 32

def coordinateArea (s : Cpu) (op : Operand) : Region :=
  match op with
  | .x => regionSlice (inputBuffer s) 0 32
  | .y => regionSlice (inputBuffer s) 32 32
  | .outputX => regionSlice (outputBuffer s) 0 32
  | .outputY => regionSlice (outputBuffer s) 32 32
  | .inverse => inverseArea s
  | .rawOne => oneArea s
  | .decoded => decodedArea s

def productFrame (s : Cpu) : Region := regionSlice (stackBuffer s) 160 56

theorem ThroughPower.slots {base : Val} {s t : Cpu} (h : ThroughPower base s t) (op : Operand) :
    slotRegion t op = coordinateArea s op := by
  cases op
  all_goals simp only [slotRegion, slotAddress, coordinateArea, regionSlice, inputBuffer, outputBuffer,
    h.output, h.input, h.sp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · unfold inverseArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
  · unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.regs.get .rsp - 120#64 + 32#64, 32⟩ : Region) = ⟨s.regs.get .rsp - 88#64, 32⟩
    congr 1
    bv_omega
  · unfold decodedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.regs.get .rsp - 120#64 + 64#64, 32⟩ : Region) = ⟨s.regs.get .rsp - 56#64, 32⟩
    congr 1
    bv_omega

theorem ThroughPower.call_frame {base : Val} {s t : Cpu} (h : ThroughPower base s t) :
    callFrame t = productFrame s := by
  unfold callFrame productFrame stackBuffer
  rw [h.sp, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
  rfl

private theorem readable_slice {a : Authority} {r : Region} (g : Readable r a) (off size : Nat)
    (fits : off + size ≤ r.bytes) : Readable (regionSlice r off size) a :=
  ⟨regionSlice_valid _ _ _ g.extent fits, fun p hit => g.read p (regionSlice_inside _ _ _ g.extent fits p hit)⟩

private theorem writable_slice {a : Authority} {r : Region} (g : Writable r a) (off size : Nat)
    (fits : off + size ≤ r.bytes) : Writable (regionSlice r off size) a :=
  ⟨regionSlice_valid _ _ _ g.extent fits, fun p hit => g.write p (regionSlice_inside _ _ _ g.extent fits p hit)⟩

theorem output_inside {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) {op : Operand}
    (dst : outputOperand op) (out : op ≠ .decoded) (p : Val) (hit : (coordinateArea s op).Contains p) :
    (outputBuffer s).Contains p := by
  cases op <;> try contradiction
  · exact regionSlice_inside _ _ _ c.output.extent (by change 0 + 32 ≤ 64; decide) p hit
  · exact regionSlice_inside _ _ _ c.output.extent (by change 32 + 32 ≤ 64; decide) p hit

theorem Invocation.product_geometry {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (h : ThroughPower base s t) : ProductGeometry t := by
  have decInside := regionSlice_inside (stackBuffer s) 280 32 c.stackRead.extent (by change 280 + 32 ≤ 336; decide)
  have x := regionSlice_inside (inputBuffer s) 0 32 c.input.extent (by change 0 + 32 ≤ 96; decide)
  have y := regionSlice_inside (inputBuffer s) 32 32 c.input.extent (by change 32 + 32 ≤ 96; decide)
  have u := regionSlice_inside (outputBuffer s) 0 32 c.output.extent (by change 0 + 32 ≤ 64; decide)
  constructor <;> simp only [h.slots]
  · exact disjoint_subsets c.stackInput decInside x
  · exact disjoint_subsets c.stackInput decInside y
  · exact disjoint_subsets c.separated u y
  · exact disjoint_subsets (fun p hits => c.stackOutput p ⟨hits.2, hits.1⟩) u decInside
  · intro p hit
    exact (regionSlices_disjoint (outputBuffer s) 0 32 32 32 c.output.extent (by change 0 + 32 ≤ 32; decide)
      (by change 32 + 32 ≤ 64; decide)) p ⟨hit.2, hit.1⟩

theorem Invocation.product_resources {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (h : ThroughPower base s t) {trace} (run : LinkedReplay (family base) a s trace t) : Resources base a t := by
  have table : modulusRegion t = regionSlice (modulusTable base) 0 40 := by
    unfold modulusRegion regionSlice
    rw [h.pool]
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have together : ∀ p, (productFrame s).Contains p → (stackBuffer s).Contains p :=
    regionSlice_inside _ _ _ c.stackRead.extent (by change 160 + 56 ≤ 336; decide)
  have sharedTable := regionSlice_inside (modulusTable base) 0 40 c.table.extent (by change 0 + 40 ≤ 104; decide)
  have tableSame (p : Val) (hit : (modulusTable base).Contains p) : t.mem.read p = s.mem.read p :=
    h.outside p (fun overlap => c.stackTable p ⟨overlap, hit⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c.access, h.live⟩
  · intro op; rw [h.slots]
    cases op
    · exact readable_slice c.input 0 32 (by change 0 + 32 ≤ 96; decide)
    · exact readable_slice c.input 32 32 (by change 32 + 32 ≤ 96; decide)
    · exact readable_slice c.outputRead 0 32 (by change 0 + 32 ≤ 64; decide)
    · exact readable_slice c.outputRead 32 32 (by change 32 + 32 ≤ 64; decide)
    · exact readable_slice c.stackRead 216 32 (by change 216 + 32 ≤ 336; decide)
    · exact readable_slice c.stackRead 248 32 (by change 248 + 32 ≤ 336; decide)
    · exact readable_slice c.stackRead 280 32 (by change 280 + 32 ≤ 336; decide)
  · intro op dest; rw [h.slots]
    cases op <;> try contradiction
    · exact writable_slice c.output 0 32 (by change 0 + 32 ≤ 64; decide)
    · exact writable_slice c.output 32 32 (by change 32 + 32 ≤ 64; decide)
    · exact writable_slice c.stackWrite 280 32 (by change 280 + 32 ≤ 336; decide)
  · rw [h.call_frame]; exact readable_slice c.stackRead 160 56 (by change 160 + 56 ≤ 336; decide)
  · rw [h.call_frame]; exact writable_slice c.stackWrite 160 56 (by change 160 + 56 ≤ 336; decide)
  · rw [table]; exact readable_slice c.table 0 40 (by change 0 + 40 ≤ 104; decide)
  · intro op; rw [h.call_frame, h.slots]
    cases op
    · exact disjoint_subsets c.stackInput together (regionSlice_inside _ _ _ c.input.extent (by change 0 + 32 ≤ 96; decide))
    · exact disjoint_subsets c.stackInput together (regionSlice_inside _ _ _ c.input.extent (by change 32 + 32 ≤ 96; decide))
    · exact disjoint_subsets c.stackOutput together (output_inside c (op := .outputX) trivial (by intro e; cases e))
    · exact disjoint_subsets c.stackOutput together (output_inside c (op := .outputY) trivial (by intro e; cases e))
    · exact regionSlices_disjoint _ 160 56 216 32 c.stackRead.extent (by decide) (by change 216 + 32 ≤ 336; decide)
    · exact regionSlices_disjoint _ 160 56 248 32 c.stackRead.extent (by decide) (by change 248 + 32 ≤ 336; decide)
    · exact regionSlices_disjoint _ 160 56 280 32 c.stackRead.extent (by decide) (by change 280 + 32 ≤ 336; decide)
  · rw [h.call_frame, table]; exact disjoint_subsets c.stackTable together sharedTable
  · intro op dst
    rw [h.slots, table]
    by_cases d : op = .decoded
    · subst op
      exact disjoint_subsets c.stackTable
        (regionSlice_inside _ _ _ c.stackRead.extent (by change 280 + 32 ≤ 336; decide)) sharedTable
    · exact disjoint_subsets c.outputTable (output_inside c dst d) sharedTable
  · rw [h.pool, ← c.primeWord]
    have eq := read_limbs_agree c.table.extent tableSame 0 (by change 0 + 32 ≤ 104; decide)
    exact congrArg _ (by simpa using eq)
  · rw [h.pool, ← c.inverseWord]
    exact congrArg BitVec.toNat (read_word_agree c.table.extent tableSame 32 (by change 32 + 8 ≤ 104; decide))
  · intro r
    exact run.keeps_code (c.access r) (c.code r)

theorem Invocation.coordinates_before_products {base : Val} {a : Authority} {s t : Cpu} (c : Invocation base a s)
    (h : ThroughPower base s t) :
    value t .x = (readLimbs s.mem (inputBuffer s).base).value ∧
      value t .y = (readLimbs s.mem ((inputBuffer s).base + 32#64)).value := by
  have same (p : Val) (hit : (inputBuffer s).Contains p) : t.mem.read p = s.mem.read p :=
    h.outside p (fun overlap => c.stackInput p ⟨overlap, hit⟩)
  unfold value slotAddress
  rw [h.input]
  have x := read_limbs_agree c.input.extent same 0 (by change 0 + 32 ≤ 96; decide)
  have y := read_limbs_agree c.input.extent same 32 (by change 32 + 32 ≤ 96; decide)
  exact ⟨congrArg _ (by simpa [inputBuffer] using x), congrArg _ y⟩

end Crypto.Secp256k1.PointAffine.X86_64
