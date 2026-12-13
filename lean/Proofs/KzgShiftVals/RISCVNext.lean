import Proofs.KzgShiftVals.RISCVIteration

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

open Crypto.Poly1305.RISCV64 (observations)

def iterationTrace (s : CPU) : List (List Access) :=
  (valueTrace s ++ Site.power.events (afterValue s)) ++ observations nextIndex (afterPower s)

private theorem advance_memory (s : CPU) : (advanced s).mem = s.mem := by
  rw [advance_effect]
  rfl

private theorem advance_index (s : CPU) : (advanced s).reg 20#5 = s.reg 20#5 + 1#64 := by
  rw [advance_effect, registers_at_pc, reg_put]
  rfl

private theorem advance_keep (s : CPU) (r : Reg) (h : r ≠ 20#5) : (advanced s).reg r = s.reg r := by
  rw [advance_effect, registers_at_pc, reg_put, if_neg h]
  split
  · rename_i zero
    subst r
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

private theorem change_final {m p q : Arm64.Memory} {writable : Addr → Prop}
    (h : MemoryChange m p writable) (after : q = p) : MemoryChange m q writable := by
  rw [after]
  exact h

attribute [local irreducible] Site.result Site.child Crypto.Poly1305.RISCV64.execute
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem next_iteration {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (state : LoopAt c s i) (fits : i < c.n) :
    Path base s (iterationTrace s) (nextState s) ∧ LoopAt c (nextState s) (i + 1) := by
  let t := afterValue s
  let u := afterPower s
  let out := nextState s
  obtain ⟨ranValue, value, destValue⟩ := update_value state fits
  obtain ⟨ranPower, power, destPower⟩ := update_power state fits ranValue value destValue
  have products := ranValue.append ranPower
  have midCode k := products.keeps_code (state.executable k) (state.loaded k)
  have latch := advance_replay power.pc (midCode .shift).2 (midCode .shift).1
  have total : Path base s (iterationTrace s) out := products.append latch
  have finalCode k := total.keeps_code (state.executable k) (state.loaded k)
  have reg (r : Reg) (member : r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg)) :
      u.reg r = s.reg r := by
    apply ((power.registers r member).trans (value.registers r member)).trans
    rw [test_effect, reg_advance]
  have kept (r : Reg) (member : r ∈ ([2#5, 9#5, 18#5, 19#5] : List Reg)) :
      out.reg r = s.reg r := by
    have h : r ≠ 20#5 := by
      intro eq
      subst r
      exact (by decide : (20#5 : Reg) ∉ [2#5, 9#5, 18#5, 19#5]) member
    have m : r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with p | p | p | p
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr (.inl p))
      · exact .inr (.inr (.inr (.inl p)))
    exact (advance_keep u r h).trans (reg r m)
  have first : MemoryChange s.mem t.mem (fun p => ((childArea c.cpu).Contains p ∨ (temporaryArea c.cpu).Contains p) ∨ (scalarArea c i).Contains p) := by
    have h := value.memory
    rw [branch_memory, show (⟨Site.value.destination (tested s), 32⟩ : Region) = scalarArea c i
      from congrArg (fun p => (⟨p, 32⟩ : Region)) destValue] at h
    exact h
  have second : MemoryChange t.mem out.mem (fun p => ((childArea c.cpu).Contains p ∨ (temporaryArea c.cpu).Contains p) ∨ (localPower c.cpu).Contains p) := by
    have h := power.memory
    rw [show (⟨Site.power.destination t, 32⟩ : Region) = localPower c.cpu
      from congrArg (fun p => (⟨p, 32⟩ : Region)) destPower] at h
    exact change_final h (advance_memory u)
  have combined := state.memory.trans ((first.weaken (fun p h => h.elim
      (fun hp => Or.inl (hp.elim (child_member c p) (temporary_inside c p))) (fun hp => Or.inr (scalar_inside c fits p hp)))).trans
    (second.weaken (fun p h => Or.inl (h.elim (fun h => h.elim (child_member c p) (temporary_inside c p)) (power_inside c p)))))
  have separateValue {j : Nat} (defined : j < c.n) (p : Addr) (inside : (scalarArea c j).Contains p) :
      ¬((childArea c.cpu).Contains p ∨ (temporaryArea c.cpu).Contains p) :=
    fun h => c.stackValues p ⟨h.elim (child_member c p) (temporary_inside c p), scalar_inside c defined p inside⟩
  have afterSecond {j : Nat} (defined : j < c.n) :
      readLimbs out.mem (scalarArea c j).base = readLimbs t.mem (scalarArea c j).base :=
    second.read_scalar (scalar_valid c defined) (by decide : 32 ≤ 32) (fun p inside h => h.elim
      (separateValue defined p inside)
      (fun h => c.stackValues p ⟨power_inside c p h, scalar_inside c defined p inside⟩))
  have afterFirst {j : Nat} (defined : j < c.n) (different : j ≠ i) :
      readLimbs t.mem (scalarArea c j).base = readLimbs s.mem (scalarArea c j).base :=
    first.read_scalar (scalar_valid c defined) (by decide : 32 ≤ 32) (fun p inside h => h.elim
      (separateValue defined p inside) fun hit => by
        rcases lt_or_gt_of_ne different with before | after
        · exact values_separate c.valuesValid before fits p ⟨inside, hit⟩
        · exact values_separate c.valuesValid after defined p ⟨hit, inside⟩)
  refine ⟨total, ⟨?_, (kept 2 (by decide)).trans state.stack, (kept 9 (by decide)).trans state.values,
    (kept 18 (by decide)).trans state.count, (kept 19 (by decide)).trans state.factor, ?_, by omega, ?_,
    ?_, ?_, combined, ?_, fun j => (finalCode j).2, fun j => (finalCode j).1⟩⟩
  · change (advanced u).pc = _
    rw [advance_effect]
    change u.pc - 86#64 = _
    rw [show u.pc = _ from power.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · change (advanced u).reg 20#5 = _
    rw [advance_index, show u.reg 20#5 = s.reg 20#5 from reg 20#5 (by decide), state.index, BitVec.ofNat_add]
  · change (readLimbs (advanced u).mem _).value = _
    rw [advance_memory, ← destPower, power.value]
    rw [Fr.powNat_succ, Fr.mul_comm]
  · intro j done
    rw [afterSecond (by omega : j < c.n)]
    by_cases current : j = i
    · subst j
      rw [← destValue, value.value]
      rfl
    · rw [afterFirst (by omega : j < c.n) current]
      exact state.valuesDone j (by omega)
  · intro j upper bound
    rw [afterSecond bound, afterFirst bound (by omega)]
    exact state.valuesLeft j (by omega) bound
  · intro p whereSaved
    have a : ¬(childArea c.cpu).Contains p := fun h => saved_child_separate c p ⟨h, whereSaved⟩
    have temporary : ¬(temporaryArea c.cpu).Contains p := fun h => saved_temporary_separate c p ⟨h, whereSaved⟩
    have b : ¬(localPower c.cpu).Contains p := fun h => saved_power_separate c p ⟨h, whereSaved⟩
    have d : ¬(scalarArea c i).Contains p := fun h => saved_values_separate c fits p ⟨whereSaved, h⟩
    change out.mem.cells p = (entered c.cpu).mem.cells p
    have untouchedSlots : ¬((childArea c.cpu).Contains p ∨ (temporaryArea c.cpu).Contains p) :=
      fun h => h.elim a temporary
    have afterPower : out.mem.cells p = t.mem.cells p :=
      second.untouched p (fun h => h.elim untouchedSlots b)
    have afterValue : t.mem.cells p = s.mem.cells p :=
      first.untouched p (fun h => h.elim untouchedSlots d)
    exact afterPower.trans (afterValue.trans (state.stackSaved p whereSaved))

end Crypto.Kzg.ShiftVals.RISCV64
