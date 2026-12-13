import Proofs.KzgShiftVals.RISCVInvoke
import Proofs.KzgShiftVals.RISCVBookends

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Baseline (Region)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

open Crypto.Poly1305.RISCV64 (observations)

def valueTrace (s : CPU) : List (List Access) :=
  observations testIndex s ++ Site.value.events (tested s)

def afterValue (s : CPU) : CPU := Site.value.result (tested s)

def afterPower (s : CPU) : CPU := Site.power.result (afterValue s)

def nextState (s : CPU) : CPU := advanced (afterPower s)

set_option maxRecDepth 12000 in
theorem update_value {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (state : LoopAt c s i) (fits : i < c.n) :
    Path base s (valueTrace s) (afterValue s) ∧
      Site.value.Effect base (childArea c.cpu) (temporaryArea c.cpu) (tested s) (afterValue s)
        (decodeValue (inputResidue c i)) (Fr.powNat (fieldFactor c) i) ∧
      Site.value.destination (tested s) = (scalarArea c i).base := by
  let t := tested s
  obtain ⟨testPath, afterPC⟩ := checked_branch state
  have pc : t.pc = base + BitVec.ofNat 64 Site.value.start := by
    rw [afterPC, if_neg (by omega : i ≠ c.n)]
    rfl
  have same (r : Reg) : t.reg r = s.reg r := by
    change (tested s).reg r = s.reg r
    rw [test_effect]
    exact Crypto.RISCV64.reg_advance _ _ _
  have destination : Site.value.destination t = (scalarArea c i).base :=
    value_pointer ((same 20).trans state.index) ((same 9).trans state.values)
  have right : Site.value.operand t = (localPower c.cpu).base := (same 2).trans state.stack
  have destRegion : (⟨Site.value.destination t, 32⟩ : Region) = scalarArea c i :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) destination
  have powerRegion : (⟨Site.value.operand t, 32⟩ : Region) = localPower c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) right
  have current : MemoryChange c.cpu.mem t.mem (scope base c.cpu c.n).exclusive :=
    (branch_memory s).symm ▸ state.memory
  have windows := value_windows c current fits
  have left := destRegion.symm ▸ windows.1
  have write := destRegion.symm ▸ windows.2
  have power : ReadWindow t ⟨Site.value.operand t, 32⟩ := powerRegion.symm ▸ (power_windows c current).1
  have away : (childArea c.cpu).Disjoint ⟨Site.value.destination t, 32⟩ := by
    rw [destRegion]
    exact fun p h => c.stackValues p ⟨child_member c p h.1, scalar_inside c fits p h.2⟩
  have apart : (childArea c.cpu).Disjoint ⟨Site.value.operand t, 32⟩ := powerRegion.symm ▸ child_power_apart c
  have temporaryValues : (temporaryArea c.cpu).Disjoint ⟨Site.value.destination t, 32⟩ := by
    rw [destRegion]
    exact fun p h => c.stackValues p ⟨temporary_inside c p h.1, scalar_inside c fits p h.2⟩
  have temporaryPower : (temporaryArea c.cpu).Disjoint ⟨Site.value.operand t, 32⟩ :=
    powerRegion.symm ▸ (fun p h => power_temporary_apart c p h.symm : (temporaryArea c.cpu).Disjoint (localPower c.cpu))
  have input : (readLimbs t.mem (Site.value.destination t)).value = encodeValue (decodeValue (inputResidue c i)) := by
    rw [destination, branch_memory, state.valuesLeft i (Nat.le_refl _) fits]
    exact (encode_decodeValue (inputResidue c i) (c.valuesCanonical i fits)).symm
  have factor : (readLimbs t.mem (Site.value.operand t)).value = encodeValue (Fr.powNat (fieldFactor c) i) := by
    rw [right, branch_memory]
    exact state.power
  have images k := testPath.keeps_code (state.executable k) (state.loaded k)
  obtain ⟨arm, effect⟩ := Site.value.execute_call c t pc right (fun k => (images k).2)
    (fun k => (images k).1) current left power write away apart temporaryValues temporaryPower _ _ input factor
  exact ⟨testPath.append arm, effect, destination⟩

set_option maxRecDepth 12000 in
theorem update_power {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (state : LoopAt c s i) (fits : i < c.n) {earlier : List (List Access)}
    (valuePath : Path base s earlier (afterValue s))
    (effect : Site.value.Effect base (childArea c.cpu) (temporaryArea c.cpu) (tested s) (afterValue s)
      (decodeValue (inputResidue c i)) (Fr.powNat (fieldFactor c) i))
    (valueDestination : Site.value.destination (tested s) = (scalarArea c i).base) :
    Path base (afterValue s) (Site.power.events (afterValue s)) (afterPower s) ∧
      Site.power.Effect base (childArea c.cpu) (temporaryArea c.cpu) (afterValue s) (afterPower s)
        (Fr.powNat (fieldFactor c) i) (fieldFactor c) ∧
      Site.power.destination (afterValue s) = (localPower c.cpu).base := by
  let t := afterValue s
  have pc : t.pc = base + BitVec.ofNat 64 Site.power.start := effect.pc
  have register (r : Reg) (h : r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg)) :
      t.reg r = s.reg r := by
    apply (effect.registers r h).trans
    rw [test_effect, Crypto.RISCV64.reg_advance]
  have dest : Site.power.destination t = (localPower c.cpu).base := (register 2 (by decide)).trans state.stack
  have right : Site.power.operand t = (factorArea c.cpu).base := (register 19 (by decide)).trans state.factor
  have destRegion : (⟨Site.power.destination t, 32⟩ : Region) = localPower c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) dest
  have factorRegion : (⟨Site.power.operand t, 32⟩ : Region) = factorArea c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) right
  have updated : MemoryChange s.mem t.mem (fun p => ((childArea c.cpu).Contains p ∨ (temporaryArea c.cpu).Contains p) ∨ (scalarArea c i).Contains p) := by
    have out : (⟨Site.value.destination (tested s), 32⟩ : Region) = scalarArea c i :=
      congrArg (fun p => (⟨p, 32⟩ : Region)) valueDestination
    have changed := effect.memory
    rw [branch_memory, out] at changed
    exact changed
  have ambient := state.memory.trans (updated.weaken (fun p h => h.elim
    (fun hp => Or.inl (hp.elim (child_member c p) (temporary_inside c p))) (fun hp => Or.inr (scalar_inside c fits p hp))))
  have readPower : (readLimbs t.mem (Site.power.destination t)).value = encodeValue (Fr.powNat (fieldFactor c) i) := by
    rw [dest]
    have preserved : readLimbs t.mem (localPower c.cpu).base = readLimbs s.mem (localPower c.cpu).base :=
      updated.read_scalar (power_valid c) (by decide : 32 ≤ 32) (fun p hp h => h.elim
        (fun h => h.elim (fun h => child_power_apart c p ⟨h, hp⟩)
          (fun h => power_temporary_apart c p ⟨hp, h⟩))
        (fun h => c.stackValues p ⟨power_inside c p hp, scalar_inside c fits p h⟩))
    rw [preserved]
    exact state.power
  have readFactor : (readLimbs t.mem (Site.power.operand t)).value = encodeValue (fieldFactor c) := by
    rw [right]
    have preserved : readLimbs t.mem (factorArea c.cpu).base = readLimbs c.cpu.mem (factorArea c.cpu).base :=
      ambient.read_scalar c.factorValid (by decide : 32 ≤ 32) (factor_untouched c)
    rw [preserved]
    exact (encode_decodeValue _ c.factorCanonical).symm
  have areas := power_windows c ambient
  have powerIn := destRegion.symm ▸ areas.1
  have powerOut := destRegion.symm ▸ areas.2
  have factor := factorRegion.symm ▸ factor_window c ambient
  have away : (childArea c.cpu).Disjoint (factorArea c.cpu) :=
    fun p h => factor_untouched c p h.2 (Or.inl (child_member c p h.1))
  have temporaryFactor : (temporaryArea c.cpu).Disjoint (factorArea c.cpu) :=
    fun p h => factor_untouched c p h.2 (Or.inl (temporary_inside c p h.1))
  have images k := valuePath.keeps_code (state.executable k) (state.loaded k)
  obtain ⟨path, result⟩ := Site.power.execute_call c t pc dest (fun k => (images k).2)
    (fun k => (images k).1) ambient powerIn factor powerOut (destRegion.symm ▸ child_power_apart c)
    (factorRegion.symm ▸ away) (destRegion.symm ▸ (fun p h => power_temporary_apart c p h.symm : (temporaryArea c.cpu).Disjoint (localPower c.cpu)))
    (factorRegion.symm ▸ temporaryFactor) _ _ readPower readFactor
  exact ⟨path, result, dest⟩

end Crypto.Kzg.ShiftVals.RISCV64
