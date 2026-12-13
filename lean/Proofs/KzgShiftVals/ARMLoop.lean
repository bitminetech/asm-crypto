import Proofs.KzgShiftVals.ARMIteration

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem advanced_kept (s : State) (r : Reg) (different : r ≠ .x22) :
    (advanced s).readReg64 r = s.readReg64 r := by
  rw [advance_effect]
  cases r with
  | sp | xzr => rfl
  | gpr index =>
    have avoid : index ≠ 22#5 := fun equal => different (congrArg Reg.gpr equal)
    simp [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, Reg.x22, avoid,
      Ne.symm avoid]

theorem compose_iteration {base : Word} {c : Invocation base} {s u v : State} {i : Nat}
    {first second : List InstructionObservation} (loop : LoopAt c s i) (more : i < c.n)
    (value : Phase (base := base) (tested s) u first 116#64 (scalarArea c i) (localTemporary c.cpu) (expectedResidue c i))
    (power : Phase (base := base) u v second 148#64 (localPower c.cpu) (localTemporary c.cpu)
      (Crypto.Kzg.FrInverse.encodeValue (EthLib.Cryptography.Bls.Fr.powNat (fieldFactor c) (i + 1))))
    (loaded : ∀ tag, (imageAt base tag).CodeLoaded (advanced v).mem) :
    LoopAt c (advanced v) (i + 1) := by
  have afterValue : MemoryChange s.mem u.mem (fun p => (scalarArea c i).Contains p ∨ (localTemporary c.cpu).Contains p) := tested_memory s ▸ value.memory
  have correctReg (r : BitVec 5) (tracked : loopRegisters r.toNat = true) :
      v.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (power.registers.regs r tracked).trans ((value.registers.regs r tracked).trans (tested_register s _))
  have finalMemory : (advanced v).mem = v.mem := by rw [advance_effect]; rfl
  have finalStack : (advanced v).sp = v.sp := by rw [advance_effect]; rfl
  have finalStatus : (advanced v).status = v.status := by rw [advance_effect]; rfl
  have affectedPower : MemoryChange u.mem (advanced v).mem (fun p => (localPower c.cpu).Contains p ∨ (localTemporary c.cpu).Contains p) :=
    finalMemory.symm ▸ power.memory
  have overall := (loop.memory.trans (afterValue.weaken (fun p h => h.elim (fun a => Or.inr (scalar_inside c more p a)) (fun b => Or.inl (temporary_inside c p b))))).trans
    (affectedPower.weaken (fun p h => Or.inl (h.elim (local_inside c p) (temporary_inside c p))))
  have unchanged (j : Nat) (fits : j < c.n) :
      readLimbs (advanced v).mem (scalarArea c j).base = readLimbs u.mem (scalarArea c j).base :=
    affectedPower.read_scalar (scalar_valid c fits) (by change 32 ≤ 32; decide)
      (fun p member effect => c.stackValues p
        ⟨effect.elim (local_inside c p) (temporary_inside c p), scalar_inside c fits p member⟩)
  have old (j : Nat) (fits : j < c.n) (different : i ≠ j) :
      readLimbs u.mem (scalarArea c j).base = readLimbs s.mem (scalarArea c j).base :=
    afterValue.read_scalar (scalar_valid c fits) (by change 32 ≤ 32; decide)
      (fun p member effect => effect.elim (fun inWrite => off_value c more fits different p ⟨inWrite, member⟩)
        (fun inTemp => c.stackValues p ⟨temporary_inside c p inTemp, scalar_inside c fits p member⟩))
  refine ⟨advanced_site power.site, finalStatus.trans power.live,
    finalStack.trans (power.stack.trans (value.stack.trans ((tested_stack s).trans loop.stack))),
    ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, overall, ?_, loaded⟩
  · exact (advanced_kept v .x19 (by decide +kernel)).trans ((correctReg 19#5 (by decide +kernel)).trans loop.values)
  · exact (advanced_kept v .x20 (by decide +kernel)).trans ((correctReg 20#5 (by decide +kernel)).trans loop.count)
  · exact (advanced_kept v .x21 (by decide +kernel)).trans ((correctReg 21#5 (by decide +kernel)).trans loop.factor)
  · rw [advanced_index, show v.readReg64 .x22 = s.readReg64 .x22 from correctReg 22#5 (by decide +kernel),
      loop.index, BitVec.ofNat_add]
  · rw [finalMemory]
    exact power.value
  · intro j fit
    have within : j < c.n := by omega
    rw [unchanged j within]
    by_cases equal : j = i
    · subst j; exact value.value
    · rw [old j within (Ne.symm equal)]
      exact loop.valuesDone j (by omega)
  · intro j after fits
    rw [unchanged j fits, old j fits (by omega)]
    exact loop.valuesLeft j (by omega) fits
  · intro p held
    have noPower := fun powerByte => locals_separate c p ⟨powerByte, held⟩
    have noValue := fun valueByte => c.stackValues p ⟨saved_inside c p held, scalar_inside c more p valueByte⟩
    have noTemp := fun inTemp => temporary_saves c p ⟨inTemp, held⟩
    exact (affectedPower.untouched p (Or.elim · noPower noTemp)).trans
      ((afterValue.untouched p (Or.elim · noValue noTemp)).trans (loop.stackSaved p held))

theorem one_iteration {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (loop : LoopAt c s i) (more : i < c.n) :
    ∃ trace next, trace.length = 459 ∧ LinkedExecution (imageAt base) s trace next ∧ LoopAt c next (i + 1) := by
  obtain ⟨guard, guardSize, guardPath⟩ := test_linked loop
  obtain ⟨first, u, value⟩ := value_phase loop more
  have firstPath := guardPath.append value.path
  obtain ⟨second, v, power⟩ := power_phase loop more value (fun tag => firstPath.keeps_code (loop.loaded tag))
  have secondPath := firstPath.append power.path
  obtain ⟨latch, latchSize, latchPath⟩ := latch_linked power.site (secondPath.keeps_code (loop.loaded .shift)) power.live
  have path := secondPath.append latchPath
  refine ⟨_, advanced v, ?_, path, compose_iteration loop more value power (fun tag => path.keeps_code (loop.loaded tag))⟩
  simp only [List.length_append, guardSize, value.cost, power.cost, latchSize]
  decide +kernel

theorem run_loop {base : Word} {c : Invocation base} {s : State} {i : Nat} (loop : LoopAt c s i) :
    ∃ trace out, trace.length = 459 * (c.n - i) ∧
      LinkedExecution (imageAt base) s trace out ∧ LoopAt c out c.n := by
  generalize hsteps : c.n - i = remaining
  induction remaining generalizing s i with
  | zero =>
    have eq : i = c.n := by have := loop.range; omega
    subst i
    exact ⟨[], s, rfl, .nil _ loop.live, loop⟩
  | succ remaining ih =>
    have more : i < c.n := by omega
    obtain ⟨first, mid, lengthFirst, initial, next⟩ := one_iteration loop more
    obtain ⟨rest, out, lengthRest, later, result⟩ := ih next (by omega)
    refine ⟨first ++ rest, out, ?_, initial.append later, result⟩
    rw [List.length_append, lengthFirst, lengthRest]
    omega

end Crypto.Kzg.ShiftVals.ARM64
