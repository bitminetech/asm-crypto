import Proofs.Secp256k1PointMul.ARMEntryFrame

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

theorem local_slice {base : BitVec 64} {s t : State} (o : Opened base s t) (off size : Nat) :
    regionSlice (traceWorkspace t) off size = regionSlice (callerStack s) off size := by
  unfold traceWorkspace callerStack stackRegion regionSlice
  rw [o.stack]
  congr 1
  bv_omega

theorem low_workspace {base : BitVec 64} {s t : State} (o : Opened base s t) :
    traceWorkspace t = regionSlice (callerStack s) 0 832 := by
  unfold traceWorkspace callerStack stackRegion regionSlice
  rw [o.stack]
  congr 1
  bv_omega

theorem Opened.keeps_shared {base : BitVec 64} {s t : State} (c : Invocation base s)
    (o : Opened base s t) {r : Region} (apart : (callerStack s).Disjoint r) :
    ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p := by
  intro p hit
  exact o.keeps c.stackRead.valid p (fun saved => apart p
    ⟨regionSlice_inside _ _ _ c.stackRead.valid (by change 832 + 96 ≤ 928; decide) p saved, hit⟩)

theorem Invocation.open_work {base : BitVec 64} {s t : State} {events} (c : Invocation base s)
    (o : Opened base s t) (path : LinkedExecution (imageAt base) s events t) :
    Work base t ∧ WithScalar t ∧ scalarValue t = (readLimbs s.mem (scalarBuffer s).base).value ∧
    (readLimbs t.mem ((constants base).base + 40#64)).value = infinity.y.raw.val := by
  have workspace := low_workspace o
  have fit : 0 + 832 ≤ (callerStack s).bytes := by change _ ≤ 928; decide
  have subset := regionSlice_inside (callerStack s) 0 832 c.stackRead.valid fit
  have valid := regionSlice_valid _ _ _ c.stackRead.valid fit
  have constantsAgree := o.keeps_shared c c.stackTable
  have value0 := read_limbs_on c.table.valid constantsAgree 0 (by decide : 0 + 32 ≤ 304)
  have value1 := read_word_on c.table.valid constantsAgree 32 (by decide : 32 + 8 ≤ 304)
  have value2 := read_limbs_on c.table.valid constantsAgree 272 (by decide : 272 + 32 ≤ 304)
  have valueOne := read_limbs_on c.table.valid constantsAgree 40 (by decide : 40 + 32 ≤ 304)
  have scalar : scalarRegion t = scalarBuffer s := by unfold scalarRegion scalarBuffer; rw [o.scalar]; rfl
  have scalarAgree := read_limbs_on c.scalar.valid (o.keeps_shared c c.stackScalar) 0 (by decide : 0 + 32 ≤ 32)
  have keepsR (p : BitVec 64) (h : s.mem.canRead p 1 = true) :=
    Crypto.BlsFp2SignBit.ARM64.keeps_readable path p 1 h
  have keepsW (p : BitVec 64) := Crypto.BlsFp2SignBit.ARM64.keeps_writable path p 1
  refine ⟨⟨o.live, ?_, ?_, ?_, ?_, ?_, fun r => path.keeps_code (c.loaded r), ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · change (t.sp &&& 15#64 == 0#64) = true
    rw [o.stack]
    have a : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp c.aligned
    apply beq_iff_eq.mpr
    exact Crypto.BlsFpFromBytes64.ARM64.aligned_sub _ _ a (by decide +kernel)
  · rw [workspace]
    exact ⟨valid, fun p h => keepsR p (c.stackRead.read p (subset p h))⟩
  · rw [workspace]
    exact ⟨valid, fun p h => (keepsW p).trans (c.stackWrite.write p (subset p h))⟩
  · exact ⟨c.table.valid, fun p h => keepsR p (c.table.read p h)⟩
  · rw [workspace]
    exact disjoint_subsets c.stackTable subset (fun _ h => h)
  · simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at value0
    rw [value0]
    exact c.primeWord
  · rw [value1]
    exact c.inverseWord
  · rw [value2]
    exact c.coefficientWord
  · rw [scalar]
    exact ⟨c.scalar.valid, fun p h => keepsR p (c.scalar.read p h)⟩
  · rw [workspace, scalar]
    exact disjoint_subsets c.stackScalar subset (fun _ h => h)
  · unfold scalarValue
    rw [scalar]
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at scalarAgree
    rw [scalarAgree]
  · rw [valueOne]
    exact c.oneWord

theorem Invocation.input_frame {base : BitVec 64} {s t : State} {events} (c : Invocation base s)
    (o : Opened base s t) (path : LinkedExecution (imageAt base) s events t) : InputFrame t := by
  have inPart (i : Fin 3) : initialCoordinate t i = regionSlice (inputBuffer s) (32 * i.val) 32 := by
    simp [initialCoordinate, regionSlice, o.input]
  have outPart (i : Fin 3) : initialLocal t i = regionSlice (callerStack s) (736 + 32 * i.val) 32 := by
    unfold initialLocal
    rw [← local_slice o]
    unfold regionSlice traceWorkspace stackRegion
    congr 1
    change t.sp + BitVec.ofNat 64 (192 + 32 * i.val) =
      t.sp + 288#64 - 832#64 + BitVec.ofNat 64 (736 + 32 * i.val)
    rw [BitVec.ofNat_add 736, ← BitVec.add_assoc]
    have atBase : t.sp + 288#64 - 832#64 + 736#64 = t.sp + 192#64 := by bv_omega
    rw [atBase, BitVec.ofNat_add 192, BitVec.add_assoc]
  have fit (i : Fin 3) : 32 * i.val + 32 ≤ (inputBuffer s).bytes := by
    change _ ≤ 96
    have := i.isLt
    omega
  have inside (i : Fin 3) : 736 + 32 * i.val + 32 ≤ (callerStack s).bytes := by
    change _ ≤ 928
    have := i.isLt
    omega
  have readable : Crypto.P256.PointLoad.ARM64.Readable t.mem (inputBuffer s) :=
    ⟨c.input.valid, fun p hit => Crypto.BlsFp2SignBit.ARM64.keeps_readable path p 1 (c.input.read p hit)⟩
  have writable : Crypto.P256.PointLoad.ARM64.Writable t.mem (callerStack s) :=
    ⟨c.stackWrite.valid, fun p hit => (Crypto.BlsFp2SignBit.ARM64.keeps_writable path p 1).trans
      (c.stackWrite.write p hit)⟩
  constructor
  · intro i; rw [inPart]; exact regionSlice_valid _ _ _ c.input.valid (fit i)
  · intro i; rw [outPart]; exact regionSlice_valid _ _ _ c.stackWrite.valid (inside i)
  · intro i; rw [inPart]; exact PointDouble.ARM64.read_block _ _ readable _ (fit i)
  · intro i; rw [outPart]; exact PointDouble.ARM64.write_block _ _ writable _ (inside i)
  · intro i j; rw [inPart, outPart]; exact disjoint_subsets c.stackInput
      (regionSlice_inside _ _ _ c.stackRead.valid (inside i)) (regionSlice_inside _ _ _ c.input.valid (fit j))
  · intro i j different
    rw [outPart, outPart]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => different (Fin.ext h)) with h | h
    · exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by omega) (inside j)
    · intro address hit
      exact regionSlices_disjoint _ _ _ _ _ c.stackWrite.valid (by omega) (inside i) address ⟨hit.2, hit.1⟩

end Crypto.Secp256k1.PointMul.ARM64
