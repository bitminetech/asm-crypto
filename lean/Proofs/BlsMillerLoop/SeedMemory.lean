import Proofs.BlsMillerLoop.Seeding
import Proofs.BlsMillerLoop.Pool
import Proofs.BlsFp12CyclotomicPow.ARMZeroSeedMemory

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsMillerLoop

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside
  prefix_valid prefix_subset slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsMillerAdd (fill Pool)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne initialized_value)

def copiedXY (m : Arm64.Memory) (p : Word) := copyWords m (p+288#64) p 24

def seedMemory (m : Arm64.Memory) (p src : Word) :=
  fill (copiedXY m p) (p+480#64) src 6

structure OnePool (b : Buffers) (k : Stack) (m : Arm64.Memory) (src : Word) : Prop where
  area : Protected b k (copiedRegion src 6)
  value : (readWords m src).value = 2^384 % BlsFpNeg.modulus

variable {b : Buffers} {k : Stack} {xs : List Pair} {m n : Arm64.Memory}
  {src p : Word} {i : Nat}

theorem OnePool.keep (h : OnePool b k m src) (same : Preserves b k m n) : OnePool b k n src :=
  ⟨h.area,(congrArg BlsFpNeg.Words.value (h.area.field (Nat.le_refl 48) same)).trans h.value⟩

theorem target_split (valid : (record p).Valid) :
    (copiedRegion (p+288#64) 24).Valid ∧ (fp2Region (p+480#64)).Valid ∧
    Within (copiedRegion (p+288#64) 24) (target p) ∧ Within (fp2Region (p+480#64)) (target p) ∧
    (copiedRegion (p+288#64) 24).Disjoint (fp2Region (p+480#64)) := by
  have vt := target_valid valid
  have split : fp2Region (p+480#64) = slice (target p) 192 96 := by
    unfold fp2Region slice target
    rw [BitVec.add_assoc]
    rfl
  rw [split]
  exact ⟨prefix_valid (count := 36) (by decide) vt,
    slice_valid _ 192 96 vt (by change _ ≤ 288;decide) (by decide),
    fun _ h => prefix_subset (count := 36) (by decide : 24 ≤ 36) h,
    slice_inside _ 192 96 vt (by change _ ≤ 288;decide) (by decide),by
      have sep := slices_disjoint _ 0 192 192 96 vt (by decide)
        (by change _ ≤ 288;decide) (by decide) (by decide)
      simpa only [slice,target,BitVec.add_zero] using sep⟩

theorem seed_outside (valid : (record p).Valid) (src : Word) (m : Arm64.Memory)
    (x : Word) (no : ¬(target p).Contains x) : (seedMemory m p src).cells x = m.cells x := by
  obtain ⟨xy,z,inXY,inZ,_⟩ := target_split valid
  exact (BlsMillerAdd.fill_outside z 6 (Nat.le_refl _) x (fun h => no (inZ x h))).trans
    (copied_outside _ _ _ _ xy x (fun h => no (inXY x h)))

theorem copied_xy {mid : Arm64.Memory} (valid : (record p).Valid)
    (xy : BlsMiller.Copied m mid p (p+288#64) 24)
    (z : BlsMillerAdd.SetOne (p+480#64) mid n) : BlsMiller.Copied m n p (p+288#64) 24 := by
  obtain ⟨dest,_,_,_,sep⟩ := target_split valid
  intro j
  apply Eq.trans _ (xy j)
  apply read64_eq_of_cells
  intro u
  apply z.frame
  intro hit
  refine sep _ ⟨?_,hit⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ dest _ (by change _ < 8*24;omega)

theorem Seed.assemble {mid : Arm64.Memory} (valid : (record p).Valid)
    (same : Unchanged m n (source p))
    (copy : BlsMiller.Copied m mid p (p+288#64) 24)
    (one : BlsMillerAdd.SetOne (p+480#64) mid n) : Seed m n p :=
  ⟨same.pair (source_valid valid),copied_xy valid copy one,one.value⟩

theorem copiedXY.complete (m : Arm64.Memory) (p : Word) :
    BlsMiller.Copied m (copiedXY m p) p (p + 288#64) 24 :=
  fun j => copied_word m (p+288#64) p 24 j.val j.isLt (by decide)

theorem OnePool.afterXY (h : OnePool b k m src) (v : b.Valid) (idx : i < b.count) :
    Pool (copiedXY m (b.row i)) (b.row i+480#64) src := by
  obtain ⟨xy,z,inXY,inZ,_⟩ := target_split (v.record_at idx)
  have write (x : Word) (hit : (target (b.row i)).Contains x) : written b k.full x :=
    .inr (.inr (.inr ⟨i,idx,hit⟩))
  have first : Preserves b k m (copiedXY m (b.row i)) :=
    fun x no => copied_outside m _ _ 24 xy x (fun hx => no (write x (inXY x hx)))
  exact ⟨z,h.area.valid,fun x hit => h.area.outside x (write x (inZ x hit.1)) hit.2,(h.keep first).value⟩

theorem OnePool.seed (h : OnePool b k m src) (v : b.Valid) (idx : i < b.count) :
    Seed m (seedMemory m (b.row i) src) (b.row i) := by
  have valid := v.record_at idx
  have same : Unchanged m (seedMemory m (b.row i) src) (source (b.row i)) :=
    fun x hit => seed_outside valid src m x (fun hz => apart valid x ⟨hit,hz⟩)
  exact Seed.assemble valid same (copiedXY.complete m (b.row i)) (h.afterXY v idx).complete

theorem Seeded.step (h : Seeded b xs m i) (v : b.Valid) (idx : i < b.count)
    (pool : OnePool b k m src) :
    Seeded b xs (seedMemory m (b.row i) src) (i+1) := by
  have done := pool.seed v idx
  exact h.next v idx done.xy done.z (fun p _ => seed_outside (v.record_at idx) src m p)

theorem initialized_outside (v : b.Valid) (p : Word) (no : ¬b.output.Contains p) :
    (initializeOne m b.f src).cells p = m.cells p := by
  have zeros := slice_valid _ 48 528 v.output (by change _ ≤ 576;decide) (by decide)
  have away := caller_outside_delta _ zeros p (fun hit => no
    (slice_inside _ 48 528 v.output (by change _ ≤ 576;decide) (by decide) p hit))
  unfold initializeOne
  rw [writeWords_outside _ _ _ _ p away]
  exact copied_outside _ _ _ _ (prefix_valid (count := 72) (by decide : 6 ≤ 72) v.output)
    p (fun hit => no (prefix_subset (count := 72) (by decide : 6 ≤ 72) hit))

theorem Seeded.finish (h : Seeded b xs m b.count) (v : b.Valid) (pool : OnePool b k m src) :
    Holds b (initializeOne m b.f src) (start xs) := by
  have frame : Unchanged m (initializeOne m b.f src) b.entries :=
    fun p hit => initialized_outside v p (fun out => v.outputEntries p ⟨out,hit⟩)
  apply (h.keep v frame).done
  exact (initialized_value m v.output ((BlsFp6Mul.ARM64.packed_words m src).trans pool.value)).trans
    BlsFp12CyclotomicPow.montgomery_one

#print axioms OnePool.keep
#print axioms target_split
#print axioms seed_outside
#print axioms copied_xy
#print axioms Seed.assemble
#print axioms copiedXY.complete
#print axioms OnePool.afterXY
#print axioms OnePool.seed
#print axioms Seeded.step
#print axioms initialized_outside
#print axioms Seeded.finish

end Crypto.BlsMillerLoop
