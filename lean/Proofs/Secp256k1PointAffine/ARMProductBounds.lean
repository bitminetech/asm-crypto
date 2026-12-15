import Proofs.Secp256k1PointAffine.ARMThroughPower

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_slice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

set_option maxRecDepth 18500
set_option maxHeartbeats 7000000

def decodedArea (s : State) := regionSlice (stackBuffer s) 256 32

def coordinateArea (s : State) (op : Operand) : Region :=
  match op with
  | .x => regionSlice (inputBuffer s) 0 32
  | .y => regionSlice (inputBuffer s) 32 32
  | .inverse => inverseArea s
  | .rawOne => oneArea s
  | .decoded => decodedArea s
  | .outputX => regionSlice (outputBuffer s) 0 32
  | .outputY => regionSlice (outputBuffer s) 32 32

theorem ThroughPower.coordinates {base : BitVec 64} {s t : State} (h : ThroughPower base s t) (op : Operand) :
    slotRegion t op = coordinateArea s op := by
  cases op
  all_goals simp only [slotRegion, slotAddress, coordinateArea, regionSlice, inputBuffer, outputBuffer, h.input, h.output,
    h.sp, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl]
  · unfold inverseArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide +revert)]
  · unfold oneArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide +revert)]
    change (⟨s.sp - 144#64 + 32#64, 32⟩ : Region) = ⟨s.sp - 112#64, 32⟩
    congr 1
    bv_omega

  · unfold decodedArea stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide +revert)]
    change (⟨s.sp - 144#64 + 64#64, 32⟩ : Region) = ⟨s.sp - 80#64, 32⟩
    congr 1
    bv_omega

theorem Invocation.slot_valid {base : BitVec 64} {s : State} (c : Invocation base s) (op : Operand) :
    (coordinateArea s op).Valid := by
  cases op
  · exact regionSlice_valid _ _ _ c.input.valid (by change 0 + 32 ≤ 96; decide)
  · exact regionSlice_valid _ _ _ c.input.valid (by change 32 + 32 ≤ 96; decide)
  · exact regionSlice_valid _ _ _ c.output.valid (by change 0 + 32 ≤ 64; decide)
  · exact regionSlice_valid _ _ _ c.output.valid (by change 32 + 32 ≤ 64; decide)
  · exact regionSlice_valid _ _ _ c.stackRead.valid (by change 192 + 32 ≤ 336; decide)
  · exact regionSlice_valid _ _ _ c.stackRead.valid (by change 224 + 32 ≤ 336; decide)

  · exact regionSlice_valid _ _ _ c.stackRead.valid (by change 256 + 32 ≤ 336; decide)

theorem output_inside {base : BitVec 64} {s : State} (c : Invocation base s) {op : Operand}
    (dst : outputOperand op) (out : op ≠ .decoded) (p : BitVec 64) (hit : (coordinateArea s op).Contains p) :
    (outputBuffer s).Contains p := by
  cases op <;> try contradiction
  · exact regionSlice_inside _ _ _ c.output.valid (by change 0 + 32 ≤ 64; decide) p hit
  · exact regionSlice_inside _ _ _ c.output.valid (by change 32 + 32 ≤ 64; decide) p hit

theorem Invocation.product_geometry {base : BitVec 64} {s t : State} (c : Invocation base s) (h : ThroughPower base s t) :
    ProductGeometry t := by
  have decInside := regionSlice_inside (stackBuffer s) 256 32 c.stackRead.valid (by change 256 + 32 ≤ 336; decide)
  have x := regionSlice_inside (inputBuffer s) 0 32 c.input.valid (by change 0 + 32 ≤ 96; decide)
  have y := regionSlice_inside (inputBuffer s) 32 32 c.input.valid (by change 32 + 32 ≤ 96; decide)
  have u := regionSlice_inside (outputBuffer s) 0 32 c.output.valid (by change 0 + 32 ≤ 64; decide)
  constructor <;> simp only [h.coordinates]
  · exact disjoint_subsets c.stackInput decInside x
  · exact disjoint_subsets c.stackInput decInside y
  · exact disjoint_subsets c.separated u y
  · exact disjoint_subsets (fun p hits => c.stackOutput p ⟨hits.2, hits.1⟩) u decInside
  · intro p hit
    exact (regionSlices_disjoint (outputBuffer s) 0 32 32 32 c.output.valid (by change 0 + 32 ≤ 32; decide)
      (by change 32 + 32 ≤ 64; decide)) p ⟨hit.2, hit.1⟩

theorem Invocation.product_resources {base : BitVec 64} {s t : State} (c : Invocation base s)
    (h : ThroughPower base s t) {trace} (run : LinkedExecution (imageAt base) s trace t) :
    Resources base t := by
  have table : tableRegion t = modulusTable base := by unfold tableRegion modulusTable; rw [h.pool]; rfl
  have address (op : Operand) : slotAddress t op = (coordinateArea s op).base :=
    congrArg Region.base (h.coordinates op)
  have inputGranted := retains_readable run (inputBuffer s) c.input
  have stackGranted := retains_readable run (stackBuffer s) c.stackRead
  have outputGranted := retains_readable run (outputBuffer s) c.resultReadable
  have sw := retains_writable run (stackBuffer s) c.stackWrite
  have outputWritable := retains_writable run (outputBuffer s) c.output
  have tableGranted := retains_readable run (modulusTable base) c.table
  have tableSame (p : BitVec 64) (hit : (modulusTable base).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside p (fun overlap => c.stackTable p ⟨overlap, hit⟩)
  refine ⟨fun op => (h.coordinates op).symm ▸ c.slot_valid op, ?_, ?_, table.symm ▸ c.table.valid, ?_, ?_, ?_, ?_, ?_,
    fun r => run.keeps_code (c.loaded r), h.live⟩
  · intro op
    rw [address]
    cases op
    · exact readable_block t.mem (inputBuffer s) 0 inputGranted.valid inputGranted.read (by change 0 + 32 ≤ 96; decide)
    · exact readable_block t.mem (inputBuffer s) 32 inputGranted.valid inputGranted.read (by change 32 + 32 ≤ 96; decide)
    · exact readable_block t.mem (outputBuffer s) 0 outputGranted.valid outputGranted.read (by change 0 + 32 ≤ 64; decide)
    · exact readable_block t.mem (outputBuffer s) 32 outputGranted.valid outputGranted.read (by change 32 + 32 ≤ 64; decide)
    · exact readable_block t.mem (stackBuffer s) 192 stackGranted.valid stackGranted.read (by change 192 + 32 ≤ 336; decide)
    · exact readable_block t.mem (stackBuffer s) 224 stackGranted.valid stackGranted.read (by change 224 + 32 ≤ 336; decide)
    · exact readable_block t.mem (stackBuffer s) 256 stackGranted.valid stackGranted.read (by change 256 + 32 ≤ 336; decide)
  · intro op dst
    rw [address]
    cases op <;> try contradiction
    · exact writable_block t.mem (outputBuffer s) 0 outputWritable.valid outputWritable.write (by change 0 + 32 ≤ 64; decide)
    · exact writable_block t.mem (outputBuffer s) 32 outputWritable.valid outputWritable.write (by change 32 + 32 ≤ 64; decide)
    · exact writable_block t.mem (stackBuffer s) 256 sw.valid sw.write (by change 256 + 32 ≤ 336; decide)
  · rw [h.pool]
    simpa using readable_block t.mem (modulusTable base) 0 tableGranted.valid tableGranted.read (by change 0 + 32 ≤ 104; decide)
  · rw [h.pool]
    exact caller_region_read _ _ tableGranted.valid tableGranted.read 32 8 (by change 32 + 8 ≤ 104; decide)
  · intro op dst
    rw [h.coordinates, table]
    by_cases d : op = .decoded
    · subst op
      exact disjoint_subsets c.stackTable (regionSlice_inside _ 256 32 c.stackRead.valid
        (by change 256 + 32 ≤ 336; decide)) (fun _ hit => hit)
    · exact disjoint_subsets c.outputTable (output_inside c dst d) (fun _ hit => hit)
  · rw [h.pool, ← c.primeWord]
    have read := read_limbs_on c.table.valid tableSame 0 (by change 0 + 32 ≤ 104; decide)
    exact congrArg Crypto.P256.ModAdd.Words.value (by simpa using read)
  · rw [h.pool, ← c.inverseWord]
    exact congrArg BitVec.toNat (read_word_on c.table.valid tableSame 32 (by change 32 + 8 ≤ 104; decide))

theorem Invocation.coordinates_before_products {base : BitVec 64} {s t : State} (c : Invocation base s)
    (h : ThroughPower base s t) :
    value t .x = (readLimbs s.mem (inputBuffer s).base).value ∧
      value t .y = (readLimbs s.mem ((inputBuffer s).base + 32#64)).value := by
  have same (p : BitVec 64) (hit : (inputBuffer s).Contains p) : t.mem.cells p = s.mem.cells p :=
    h.outside p (fun overlap => c.stackInput p ⟨overlap, hit⟩)
  unfold value slotAddress
  rw [h.input]
  have x := read_limbs_on c.input.valid same 0 (by change 0 + 32 ≤ 96; decide)
  have y := read_limbs_on c.input.valid same 32 (by change 32 + 32 ≤ 96; decide)
  exact ⟨congrArg _ (by simpa [inputBuffer] using x), congrArg _ y⟩

end Crypto.Secp256k1.PointAffine.ARM64
