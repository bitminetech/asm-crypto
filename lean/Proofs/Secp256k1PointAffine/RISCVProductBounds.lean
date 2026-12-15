import Proofs.Secp256k1PointAffine.RISCVThroughPower
import Proofs.Secp256k1PointAffine.RISCVThreeProducts

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets stackRegion_slice)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable codeRegion)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def decodedArea (s : CPU) := regionSlice (stackBuffer s) 304 32

def coordinateArea (s : CPU) (op : Operand) : Region :=
  match op with
  | .x => regionSlice (inputBuffer s) 0 32
  | .y => regionSlice (inputBuffer s) 32 32
  | .outputX => regionSlice (outputBuffer s) 0 32
  | .outputY => regionSlice (outputBuffer s) 32 32
  | .inverse => inverseArea s
  | .rawOne => oneArea s
  | .decoded => decodedArea s

def productFrame (s : CPU) : Region := regionSlice (stackBuffer s) 208 32

theorem ThroughPower.slots {base : Addr} {s t : CPU} (h : ThroughPower base s t) (op : Operand) :
    slotRegion t op = coordinateArea s op := by
  cases op
  all_goals simp only [slotRegion, slotAddress, coordinateArea, regionSlice, inputBuffer, outputBuffer,
    h.output, h.input, h.sp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · unfold inverseArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
  · unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2 - 160#64 + 32#64, 32⟩ : Region) = ⟨s.reg 2 - 128#64, 32⟩
    congr 1
    bv_omega
  · unfold decodedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2 - 160#64 + 64#64, 32⟩ : Region) = ⟨s.reg 2 - 96#64, 32⟩
    congr 1
    bv_omega

theorem ThroughPower.call_frame {base : Addr} {s t : CPU} (h : ThroughPower base s t) :
    callFrame t = productFrame s := by
  unfold callFrame productFrame stackBuffer
  rw [h.sp, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
  rfl

private theorem readable_slice {s : CPU} {r : Region} (g : Readable s.mem r) (off size : Nat)
    (fits : off + size ≤ r.bytes) (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) :
    Readable s.mem (regionSlice r off size) :=
  ⟨regionSlice_valid _ _ _ g.extent fits, aligned_add _ _ g.aligned aligned,
    fun p hit => g.bytes p (regionSlice_inside _ _ _ g.extent fits p hit)⟩

private theorem writable_slice {s : CPU} {r : Region} (g : Writable s.mem r) (off size : Nat)
    (fits : off + size ≤ r.bytes) (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) :
    Writable s.mem (regionSlice r off size) :=
  ⟨regionSlice_valid _ _ _ g.extent fits, aligned_add _ _ g.aligned aligned,
    fun p hit => g.bytes p (regionSlice_inside _ _ _ g.extent fits p hit)⟩

theorem output_inside {base : Addr} {s : CPU} (c : Invocation base s) {op : Operand}
    (dst : outputOperand op) (out : op ≠ .decoded) (p : Addr) (hit : (coordinateArea s op).Contains p) :
    (outputBuffer s).Contains p := by
  cases op <;> try contradiction
  · exact regionSlice_inside _ _ _ c.output.extent (by change 0 + 32 ≤ 64; decide) p hit
  · exact regionSlice_inside _ _ _ c.output.extent (by change 32 + 32 ≤ 64; decide) p hit

theorem Invocation.product_geometry {base : Addr} {s t : CPU} (c : Invocation base s)
    (h : ThroughPower base s t) : ProductGeometry t := by
  have decInside := regionSlice_inside (stackBuffer s) 304 32 c.stackRead.extent (by change 304 + 32 ≤ 400; decide)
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

theorem Invocation.product_resources {base : Addr} {s t : CPU} (c : Invocation base s)
    (h : ThroughPower base s t) {trace} (run : Replay (imagesAt base) s trace t) : Resources base t := by
  have table : modulusRegion t = regionSlice (modulusTable base) 0 40 := by
    unfold modulusRegion regionSlice
    rw [h.pool]
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have together : ∀ p, (productFrame s).Contains p → (stackBuffer s).Contains p :=
    regionSlice_inside _ _ _ c.stackRead.extent (by change 208 + 32 ≤ 400; decide)
  have sharedTable := regionSlice_inside (modulusTable base) 0 40 c.table.extent (by change 0 + 40 ≤ 104; decide)
  have tableSame (p : Addr) (hit : (modulusTable base).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside p (fun overlap => c.stackTable p ⟨overlap, hit⟩)
  have readInput := retain_read run c.input
  have readOutput := retain_read run c.outputRead
  have readStack := retain_read run c.stackRead
  have writeStack := retain_write run c.stackWrite
  have writeOutput := retain_write run c.output
  have readTable := retain_read run c.table
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, run.keeps_code c.code, ?_⟩
  · intro op; rw [h.slots]
    cases op
    · exact readable_slice readInput 0 32 (by change 0 + 32 ≤ 96; decide) (by decide)
    · exact readable_slice readInput 32 32 (by change 32 + 32 ≤ 96; decide) (by decide)
    · exact readable_slice readOutput 0 32 (by change 0 + 32 ≤ 64; decide) (by decide)
    · exact readable_slice readOutput 32 32 (by change 32 + 32 ≤ 64; decide) (by decide)
    · exact readable_slice readStack 240 32 (by change 240 + 32 ≤ 400; decide) (by decide)
    · exact readable_slice readStack 272 32 (by change 272 + 32 ≤ 400; decide) (by decide)
    · exact readable_slice readStack 304 32 (by change 304 + 32 ≤ 400; decide) (by decide)
  · intro op dest; rw [h.slots]
    cases op <;> try contradiction
    · exact writable_slice writeOutput 0 32 (by change 0 + 32 ≤ 64; decide) (by decide)
    · exact writable_slice writeOutput 32 32 (by change 32 + 32 ≤ 64; decide) (by decide)
    · exact writable_slice writeStack 304 32 (by change 304 + 32 ≤ 400; decide) (by decide)
  · rw [h.call_frame]; exact readable_slice readStack 208 32 (by change 208 + 32 ≤ 400; decide) (by decide)
  · rw [h.call_frame]; exact writable_slice writeStack 208 32 (by change 208 + 32 ≤ 400; decide) (by decide)
  · rw [table]; exact readable_slice readTable 0 40 (by change 0 + 40 ≤ 104; decide) (by decide)
  · intro op; rw [h.call_frame, h.slots]
    cases op
    · exact disjoint_subsets c.stackInput together (regionSlice_inside _ _ _ c.input.extent (by change 0 + 32 ≤ 96; decide))
    · exact disjoint_subsets c.stackInput together (regionSlice_inside _ _ _ c.input.extent (by change 32 + 32 ≤ 96; decide))
    · exact disjoint_subsets c.stackOutput together (output_inside c (op := .outputX) trivial (by intro e; cases e))
    · exact disjoint_subsets c.stackOutput together (output_inside c (op := .outputY) trivial (by intro e; cases e))
    · exact regionSlices_disjoint _ 208 32 240 32 c.stackRead.extent (by decide) (by change 240 + 32 ≤ 400; decide)
    · exact regionSlices_disjoint _ 208 32 272 32 c.stackRead.extent (by decide) (by change 272 + 32 ≤ 400; decide)
    · exact regionSlices_disjoint _ 208 32 304 32 c.stackRead.extent (by decide) (by change 304 + 32 ≤ 400; decide)
  · rw [h.call_frame, table]; exact disjoint_subsets c.stackTable together sharedTable
  · intro op dst
    rw [h.slots, table]
    by_cases d : op = .decoded
    · subst op
      exact disjoint_subsets c.stackTable
        (regionSlice_inside _ _ _ c.stackRead.extent (by change 304 + 32 ≤ 400; decide)) sharedTable
    · exact disjoint_subsets c.outputTable (output_inside c dst d) sharedTable
  · rw [h.pool, ← c.primeWord]
    have eq := read_limbs_on c.table.extent tableSame 0 (by change 0 + 32 ≤ 104; decide)
    exact congrArg _ (by simpa using eq)
  · rw [h.pool, ← c.inverseWord]
    exact congrArg BitVec.toNat (read_word_on c.table.extent tableSame 32 (by change 32 + 8 ≤ 104; decide))
  · intro r
    cases r with
    | wrapper => exact run.keeps_exec c.wrapperExec
    | leaf sub =>
      apply run.keeps_exec (r := .leaf sub)
      refine ⟨c.codeAligned sub, (allPerm_true_iff _ _ _ _).mpr ?_⟩
      intro off hit
      exact (allPerm_true_iff _ _ _ _).mp (c.codeExec sub) off (by
        change off < Crypto.Keccak256.byteLength ((powerImages base).bytes sub) + 2
        change off < Crypto.Keccak256.byteLength ((powerImages base).bytes sub) at hit
        omega)

theorem Invocation.coordinates_before_products {base : Addr} {s t : CPU} (c : Invocation base s)
    (h : ThroughPower base s t) :
    value t .x = (readLimbs s.mem (inputBuffer s).base).value ∧
      value t .y = (readLimbs s.mem ((inputBuffer s).base + 32#64)).value := by
  have same (p : Addr) (hit : (inputBuffer s).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside p (fun overlap => c.stackInput p ⟨overlap, hit⟩)
  unfold value slotAddress
  rw [h.input]
  have x := read_limbs_on c.input.extent same 0 (by change 0 + 32 ≤ 96; decide)
  have y := read_limbs_on c.input.extent same 32 (by change 32 + 32 ≤ 96; decide)
  exact ⟨congrArg _ (by simpa [inputBuffer] using x), congrArg _ y⟩

end Crypto.Secp256k1.PointAffine.RISCV64
