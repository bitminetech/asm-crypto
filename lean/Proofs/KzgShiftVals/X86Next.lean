import Proofs.KzgShiftVals.X86Iteration

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def iterationTrace (s : Cpu) : List Event :=
  (valueTrace s ++ Site.power.events (afterValue s)) ++ wrapperEvents nextIndex (afterPower s)

private theorem move_memory_frame {source before after : Mem} {changed : Val → Prop}
    (frame : MemoryFrame source before changed) (here : after = before) :
    MemoryFrame source after changed := by
  rw [here]
  exact frame

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem next_iteration {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (state : LoopAt c s i) (fit : i < c.n) :
    LinkedReplay base c.authority s (iterationTrace s) (nextState s) ∧ LoopAt c (nextState s) (i + 1) := by
  let t := afterValue s
  let u := afterPower s
  let out := nextState s
  have same := (branch_fields state).2.1
  obtain ⟨a, value, destValue⟩ := update_value state fit
  obtain ⟨b, power, destPower⟩ := update_power state fit a value destValue
  have before := a.append b
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have mulRights : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.authority :=
    ⟨c.multiplyCode.code, c.multiplyCode.separate⟩
  have atLatch : u.rip = base + 0xa8#64 := power.pc
  have path : LinkedReplay base c.authority s (iterationTrace s) out :=
    before.append (latch_path c atLatch power.live (before.keeps_code rights state.wrapper))
  obtain ⟨back, regs, mem, live⟩ := advance_effect atLatch power.live (test_target c)
  have sp : u.regs.get .rsp = s.regs.get .rsp :=
    power.stack.trans (value.stack.trans (congrArg (Regs.get · .rsp) same))
  have register (r : GPR) (member : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR)) :
      u.regs.get r = s.regs.get r :=
    (power.keep r member).trans ((value.keep r member).trans (congrArg (Regs.get · r) same))
  have kept (r : GPR) (diff : .r13 ≠ r) (facts : u.regs.get r = s.regs.get r) :
      out.regs.get r = s.regs.get r := by
    change (advanced u).regs.get r = _
    rw [regs, Regs.get_set_ne _ _ _ _ diff]
    exact facts
  have first := value_changed state value destValue
  have second : MemoryFrame t.mem out.mem (Changed c (powerArea c.cpu)) := by
    have frame := power.memory
    rw [show (⟨Site.power.dest t, 32⟩ : Region) = powerArea c.cpu
      from congrArg (fun p => (⟨p, 32⟩ : Region)) destPower] at frame
    exact move_memory_frame frame mem
  have ambient : MemoryFrame c.cpu.mem out.mem (scope base c.cpu c.n).exclusive :=
    state.memory.trans ((first.weaken (fun p h => h.elim (fun a => Or.inl (spill_inside c p a)) (fun rest =>
      rest.elim (fun a => Or.inl (link_inside c p a))
        (fun h => h.elim (fun a => Or.inl (temporary_inside c p a)) (fun a => Or.inr (scalar_inside c fit p a)))))).trans
      (second.weaken (fun p h => Or.inl (h.elim (spill_inside c p) (fun rest =>
        rest.elim (link_inside c p) (fun h => h.elim (temporary_inside c p) (power_inside c p)))))))
  have afterSecond {j : Nat} (defined : j < c.n) :
      readLimbs out.mem (scalarArea c j).base = readLimbs t.mem (scalarArea c j).base :=
    second.read_scalar (scalar_valid c defined) (by decide : 32 ≤ 32) (fun p h changed =>
      c.stackValues p ⟨changed.elim (spill_inside c p) (fun rest =>
        rest.elim (link_inside c p) (fun h => h.elim (temporary_inside c p) (power_inside c p))), scalar_inside c defined p h⟩)
  have afterFirst {j : Nat} (defined : j < c.n) (different : j ≠ i) :
      readLimbs t.mem (scalarArea c j).base = readLimbs s.mem (scalarArea c j).base :=
    first.read_scalar (scalar_valid c defined) (by decide : 32 ≤ 32) (fun p inside h => h.elim
      (fun spill => c.stackValues p ⟨spill_inside c p spill, scalar_inside c defined p inside⟩)
      (fun rest => rest.elim (fun link => c.stackValues p ⟨link_inside c p link, scalar_inside c defined p inside⟩)
      (fun last => last.elim (fun hit => c.stackValues p ⟨temporary_inside c p hit, scalar_inside c defined p inside⟩)
      (fun hit => by
        rcases lt_or_gt_of_ne different with earlier | later
        · exact values_separate c.valuesValid earlier fit p ⟨inside, hit⟩
        · exact values_separate c.valuesValid later defined p ⟨hit, inside⟩))))
  refine ⟨path, ⟨back, live, (kept .rsp (by decide) sp).trans state.stack,
    (kept .rbx (by decide) (register .rbx (by decide))).trans state.values,
    (kept .rbp (by decide) (register .rbp (by decide))).trans state.count,
    (kept .r12 (by decide) (register .r12 (by decide))).trans state.factor,
    ?_, by omega, ?_, ?_, ?_, ambient, ?_, path.keeps_code rights state.wrapper,
    path.keeps_code mulRights state.multiply⟩⟩
  · change (advanced u).regs.get .r13 = _
    rw [regs, Regs.get_set_same, register .r13 (by decide), state.index, BitVec.ofNat_add]
  · change (readLimbs (advanced u).mem _).value = _
    rw [mem, ← destPower, power.value, Fr.powNat_succ, Fr.mul_comm]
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
  · intro p atSaved
    have noSpill : ¬(spillArea c.cpu).Contains p := fun h => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
      c.stack_valid (by decide : 0 + 40 ≤ 120) (by decide : 120 + 48 ≤ 168) p ⟨h, atSaved⟩
    have noLink : ¬(innerLink c.cpu).Contains p := fun h => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
      c.stack_valid (by decide : 40 + 8 ≤ 120) (by decide : 120 + 48 ≤ 168) p ⟨h, atSaved⟩
    have noPower : ¬(powerArea c.cpu).Contains p := fun h => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
      c.stack_valid (by decide : 48 + 32 ≤ 120) (by decide : 120 + 48 ≤ 168) p
      ⟨(power_slice c.cpu).symm ▸ h, atSaved⟩
    have noTemporary : ¬(temporaryArea c.cpu).Contains p := fun h => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _
      c.stack_valid (by decide : 80 + 32 ≤ 120) (by decide : 120 + 48 ≤ 168) p ⟨h, atSaved⟩
    have noValue : ¬(scalarArea c i).Contains p :=
      fun h => c.stackValues p ⟨saved_inside c p atSaved, scalar_inside c fit p h⟩
    exact (second p (fun h => h.elim noSpill (fun r => r.elim noLink (fun h => h.elim noTemporary noPower)))).trans
      ((first p (fun h => h.elim noSpill (fun r => r.elim noLink (fun h => h.elim noTemporary noValue)))).trans (state.saved p atSaved))

end Crypto.Kzg.ShiftVals.X86_64
