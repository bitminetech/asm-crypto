import Proofs.Secp256k1LiftX.Storage

namespace Crypto.Secp256k1.LiftX

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModMul (radix)

structure Storage.Constants (d : Storage) (m : Arm64.Memory) : Prop where
  modulus : (readLimbs m d.table.base).value = prime
  inverse : (m.read64 (d.table.base + 32#64)).toNat = inverseWord.toNat
  unit : (readLimbs m (d.table.base + 40#64)).value = montgomery 1
  encoding : (readLimbs m (d.table.base + 72#64)).value = radix ^ 2 % prime
  seven : (readLimbs m d.seven.base).value = montgomery 7
  exp : (readLimbs m d.exp.base).value = exponent

variable {d : Storage} {m old : Arm64.Memory}

theorem Storage.Unchanged.transfer (h : d.Valid) (same : d.Unchanged m old)
    (c : d.Constants old) : d.Constants m := by
  have keep (r : Region) (a : d.stack.Disjoint r) (b : d.work.point.Disjoint r) :
      ∀ p, r.Contains p → m.cells p = old.cells p :=
    fun p hit => same p (fun q => a p ⟨q,hit⟩) (fun q => b p ⟨q,hit⟩)
  have table := keep _ h.stackTable h.pointTable
  have zero (r : Region) (valid : r.Valid) (a : d.stack.Disjoint r) (b : d.work.point.Disjoint r)
      (fits : 32 ≤ r.bytes) : readLimbs m r.base = readLimbs old r.base := by
    simpa using read_limbs_on valid (keep _ a b) 0 fits
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [zero _ h.table h.stackTable h.pointTable (by rw [h.tableSize] <;> decide),c.modulus]
  · rw [read_word_on h.table table 32 (by rw [h.tableSize] <;> decide),c.inverse]
  · rw [read_limbs_on h.table table 40 (by rw [h.tableSize] <;> decide),c.unit]
  · rw [read_limbs_on h.table table 72 (by rw [h.tableSize] <;> decide),c.encoding]
  · rw [zero _ h.seven h.stackSeven h.pointSeven (by rw [h.sevenSize]),c.seven]
  · rw [zero _ h.exp h.stackExp h.pointExp (by rw [h.expSize]),c.exp]

theorem Storage.Valid.operand (h : d.Valid) (o : Operand) : (d.operand o).Valid := by
  cases o with
  | slot place => exact h.work.slot place
  | encoding => exact regionSlice_valid _ _ _ h.table (by rw [h.tableSize] <;> decide)
  | seven => exact h.seven
  | exponent => exact h.exp

theorem Storage.Valid.width (h : d.Valid) (o : Operand) : (d.operand o).bytes = 32 := by
  cases o with
  | slot | encoding => rfl
  | seven => exact h.sevenSize
  | exponent => exact h.expSize

theorem Storage.Valid.nestedOperand (h : d.Valid) (o : Operand) :
    d.nested.Disjoint (d.operand o) := by
  cases o with
  | slot place => exact h.nestedSlot place
  | encoding =>
    exact disjoint_subsets h.stackTable h.nested
      (regionSlice_inside _ 72 32 h.table (by rw [h.tableSize] <;> decide))
  | seven => exact disjoint_subsets h.stackSeven h.nested (fun _ a => a)
  | exponent => exact disjoint_subsets h.stackExp h.nested (fun _ a => a)

theorem Storage.Valid.slotDisjoint (h : d.Valid) (slot : Slot) (r : Region)
    (a : d.stack.Disjoint r) (b : d.work.point.Disjoint r) : (d.work.slot slot).Disjoint r :=
  fun p hit => h.slotOutside slot p (fun q => a p ⟨q,hit.2⟩) (fun q => b p ⟨q,hit.2⟩) hit.1

theorem Storage.Valid.resultRight (h : d.Valid) (i : CallIndex) :
    (d.work.slot (plan i).result).Disjoint (d.operand (plan i).right) := by
  cases e : (plan i).right with
  | slot place =>
    exact h.work.disjoint (fun eq => (plan_separated i).2 (e.trans (congrArg Operand.slot eq.symm)))
  | encoding =>
    exact disjoint_subsets (h.slotDisjoint _ _ h.stackTable h.pointTable) (fun _ a => a)
      (regionSlice_inside _ 72 32 h.table (by rw [h.tableSize] <;> decide))
  | seven => exact h.slotDisjoint _ _ h.stackSeven h.pointSeven
  | exponent => exact h.slotDisjoint _ _ h.stackExp h.pointExp

theorem Storage.Constants.operands (constants : d.Constants m) {x : Nat} {i : CallIndex}
    (known : d.work.Holds m (before x i)) :
    ((readLimbs m (d.work.slot (plan i).left).base).value = left x i ∧ left x i < prime) ∧
    ((readLimbs m (d.operand (plan i).right).base).value = right x i ∧ right x i < prime) := by
  obtain ⟨a,b,_⟩ := plan_values x i
  refine ⟨known _ _ a,?_⟩
  cases e : (plan i).right with
  | slot place =>
    rw [e] at b
    exact known place _ b
  | encoding =>
    rw [e] at b
    have eq : radix ^ 2 % prime = right x i := Option.some.inj b
    rw [← eq]
    exact ⟨constants.encoding,Nat.mod_lt _ primePositive⟩
  | seven =>
    rw [e] at b
    have eq : montgomery 7 = right x i := Option.some.inj b
    rw [← eq]
    exact ⟨constants.seven,montgomery_range _⟩
  | exponent =>
    rw [e] at b
    have eq : exponent = right x i := Option.some.inj b
    rw [← eq]
    exact ⟨constants.exp,by decide +kernel⟩

end Crypto.Secp256k1.LiftX
