import Proofs.BlsFp2Sqrt.RISCVDeltaMany

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance memory_put memory_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_length runDecoded run_append run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp2Sqrt (mask)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)
open Crypto.ARM64.Imported (caller_outside_delta)

def startSelection : List Op := [addImmediate 11 2 48#64 2, move 12 18, addImmediate 13 0 6#64 2]
def deltaSetup : List Op := realInputMask ++ startSelection

private theorem delta_setup_code : checkFragment riscvInstructions 172 deltaSetup = true := by decide +kernel

structure DeltaSetup (s t : CPU) : Prop where
  ptr : t.reg 11 = s.reg 2#5+48#64
  src : t.reg 12 = s.reg 18#5
  count : t.reg 13 = 6#64
  mask : t.reg 15 = mask (s.reg 5#5 == 0)
  pc : t.pc = s.pc+14#64
  memory : t.mem = s.mem

private theorem delta_setup (s : CPU) : DeltaSetup s (runDecoded deltaSetup s) := by
  have flags := input_mask_value s
  have complete : runDecoded deltaSetup s = runDecoded startSelection (runDecoded realInputMask s) := run_append _ _ _
  rw [complete]
  let f := runDecoded realInputMask s
  have startPC : f.pc = s.pc+8#64 := Crypto.AES128CTR.RISCV64.linear_run_pc _ _ (by decide +kernel)
  have startSP : f.reg 2 = s.reg 2 := run_keeps_register _ _ _ (by decide +kernel)
  have startInput : f.reg 18 = s.reg 18 := run_keeps_register _ _ _ (by decide +kernel)
  have unchanged : f.mem = s.mem := rfl
  have head : (runDecoded startSelection f).reg 15 = f.reg 15 :=
    run_keeps_register _ _ _ (by decide +kernel)
  change DeltaSetup s (runDecoded startSelection f)
  refine ⟨?_, ?_, ?_, head.trans flags, ?_, ?_⟩ <;>
    simp (config := {decide := true}) only [startSelection, runDecoded, List.foldl_cons, List.foldl_nil,
      step_addi, select_move_step, reg_put, reg_advance, Crypto.RISCV64.reg_zero, pc_put, pc_advance, memory_put,
      memory_advance, if_neg, if_pos, BitVec.zero_add, BitVec.add_assoc, startPC, startSP, startInput, unchanged]
  all_goals rfl

private theorem delta_setup_run {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (pc : s.pc = base+172#64) :
    Replay riscvInstructions base s (observations deltaSetup s) (runDecoded deltaSetup s) :=
  fragment_replay delta_setup_code pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper)
    ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def deltaInput (s : CPU) : Fp := if (inputFp s 1).isZero then inputFp s 0 else halfSum s

structure DeltaReady {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  ready : AtCall c 7 out
  input : BodyMemory c out
  tag : out.reg 19 = normTag c.cpu
  numeric : workspace c.cpu out 1 = fromFp (deltaInput c.cpu)

private theorem selection_rights {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (lhs : s.reg 11 = (slot c.cpu 1).base) (rhs : s.reg 12 = (inputArea c.cpu).base) :
    DeltaRights s := by
  have a := slot_window c 1
  have src := coefficient_window c 0
  have sourceEq : (coefficient c.cpu 0).base = (inputArea c.cpu).base := by
    change (inputArea c.cpu).base+0#64 = _
    rw [BitVec.add_zero]
  have right : s.reg 12 = (coefficient c.cpu 0).base := rhs.trans sourceEq.symm
  have inputRead := range_read src.extent src.aligned (fun p h => ctx.canRead p (c.readInput p (coefficient_inside c 0 h)))
  have slotRead := range_read a.extent a.aligned (fun p h => ctx.canRead p (c.readStack p (slot_inside c 1 h)))
  have slotWrite := range_write a.extent a.aligned (fun p h => ctx.canWrite p (c.writeStack p (slot_inside c 1 h)))
  have shape : Crypto.BlsFp2Mul.fieldRegion (coefficient c.cpu 0).base = coefficient c.cpu 0 := rfl
  have target : Crypto.BlsFp2Mul.fieldRegion (slot c.cpu 1).base = slot c.cpu 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [right, shape]; exact src.extent
  · rw [lhs, target]; exact a.extent
  · rw [right, lhs, shape, target]
    intro p ⟨l,r⟩
    exact c.stackInput p ⟨slot_inside c 1 l, coefficient_inside c 0 r⟩
  · intro i
    rw [right]
    have allowed := inputRead (8 * Fin.val i) (by omega) (by have := i.isLt; change 8 * Fin.val i+8 ≤ 48; omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at allowed
    exact allowed.2
  · intro i
    rw [lhs]
    have allowed := slotRead (8 * Fin.val i) (by omega) (by have := i.isLt; change 8 * Fin.val i+8 ≤ 48; omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at allowed
    exact allowed.2
  · intro i
    rw [lhs]
    have allowed := slotWrite (8 * Fin.val i) (by omega) (by have := i.isLt; change 8 * Fin.val i+8 ≤ 48; omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true] at allowed
    exact allowed.2
  · rw [right]; exact src.aligned
  · rw [lhs]; exact a.aligned

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem delta_stage {base : Addr} {c : Invocation base} {s t : CPU}
    (mid : Midpoint c s) (scanned : ZeroScanned c s t) :
    ∃ a b, let prep := runDecoded deltaSetup t
      let out := deltaMany prep 6
      Native c t (a ++ b) out ∧ DeltaReady c out ∧
      a = observations deltaSetup t ∧ b = deltaSchedule (base+186#64) (slot c.cpu 1).base (inputArea c.cpu).base 6 := by
  let prep := runDecoded deltaSetup t
  let out := deltaMany prep 6
  let real := (inputFp c.cpu 1).isZero
  have head := delta_setup_run scanned.context scanned.pc
  have check := delta_setup t
  have atPrep := scanned.context.advance head
  have pc : prep.pc = base+186#64 := by
    rw [show prep.pc = _ from check.pc, scanned.pc, BitVec.add_assoc]; rfl
  have lhs : prep.reg 11 = (slot c.cpu 1).base := check.ptr.trans (pointer_address scanned.pointers (.work 1))
  have rhs : prep.reg 12 = (inputArea c.cpu).base := check.src.trans scanned.pointers.input
  have eq : (t.reg 5#5 == 0) = real := Bool.eq_iff_iff.mpr
    ⟨fun h => scanned.isReal.mp (beq_iff_eq.mp h), fun h => beq_iff_eq.mpr (scanned.isReal.mpr h)⟩
  have m : prep.reg 15 = mask real := check.mask.trans (congrArg mask eq)
  have grants := selection_rights atPrep lhs rhs
  have loop := delta_many_linked atPrep real m check.count grants pc 6 (by decide)
  have effect := delta_many prep real m check.count grants 6 (by decide)
  have keep (r : Reg) (known : r ∈ ([2,9,18,19,21] : List Reg)) : out.reg r = t.reg r := by
    have static : ∀ r ∈ ([2,9,18,19,21] : List Reg),
        (∀ i ∈ deltaPacket, i.registerTarget ≠ some r) ∧ (∀ i ∈ deltaSetup, i.registerTarget ≠ some r) :=
      by decide +kernel
    exact (delta_keeps prep 6 r (static r known).1).trans (run_keeps_register _ _ _ (static r known).2)
  have next : out.pc = base+BitVec.ofNat 64 (site 7).start := by
    rw [effect.pc, if_pos (by decide : (6 : Nat) = 6), pc, BitVec.add_assoc]; rfl
  have outside (p : Addr) (h : ¬(slot c.cpu 1).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [show out.mem = _ from effect.memory, deltaMemory, lhs]
    have stable := Crypto.HMACSHA256.ARM64.writeWords_outside prep.mem _ (deltaWord prep real) 6 p
      (caller_outside_delta _ (slot_window c 1).extent p h)
    exact stable.trans (congrArg (fun mem : Arm64.Memory => mem.cells p) (check.memory.trans scanned.memory))
  have stable : BodyMemory c out :=
    ⟨fun p h => (outside p (fun w => c.stackInput p ⟨slot_inside c 1 w, h⟩)).trans (mid.input.input p h),
      fun p child slots => (outside p (slots 1)).trans (mid.input.frame p child slots)⟩
  have std : workspace c.cpu out 1 = fromFp (deltaInput c.cpu) := by
    have numerical := congrArg Crypto.BlsFpNeg.Words.value (delta_value prep real)
    rw [lhs, rhs, check.memory, scanned.memory] at numerical
    change (readWords out.mem (slot c.cpu 1).base).value = _
    rw [effect.memory, numerical, deltaInput]
    by_cases h : real = true
    · rw [if_pos h, if_pos h]
      have original := input_at mid.input 0
      change (readWords s.mem ((inputArea c.cpu).base+0#64)).value = _ at original
      rwa [BitVec.add_zero] at original
    · rw [if_neg h, if_neg h]
      exact mid.value
  have lead : Native c t _ prep := .segment (i := .wrapper) scanned.context.mapped scanned.context.scopePermissions wrapper_sail head
  have tail : Native c prep _ out := .segment (i := .wrapper) atPrep.mapped atPrep.scopePermissions wrapper_sail loop
  refine ⟨_, _, .append lead tail, ⟨⟨next, ?_, atPrep.advance loop⟩, stable, ?_, std⟩, rfl, ?_⟩
  · exact ⟨(keep 2 (by decide)).trans scanned.pointers.work, (keep 18 (by decide)).trans scanned.pointers.input,
      (keep 9 (by decide)).trans scanned.pointers.output, (keep 21 (by decide)).trans scanned.pointers.exponent⟩
  · exact (keep 19 (by decide)).trans (scanned.tag.trans mid.tag)
  · rw [pc, lhs, rhs]

theorem delta_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d)
    {s t : CPU} (a : Midpoint c s) (b : Midpoint d t) :
    ∃ x y events, events.length = 98 ∧ Native c s events x ∧ Native d t events y ∧ DeltaReady c x ∧ DeltaReady d y := by
  obtain ⟨s1,t1, scan, scanCount, firstS, firstT, ctxS, ctxT⟩ := zero_stage pub a b
  obtain ⟨sa,sb, pathS, rs, ha, hb⟩ := delta_stage a ctxS
  obtain ⟨ta,tb, pathT, rt, hc, hd⟩ := delta_stage b ctxT
  have prep : observations deltaSetup s1 = observations deltaSetup t1 :=
    sized_phase_public (show sizedPhaseChecked 48 [] [] deltaSetup = true by decide +kernel)
      (by decide +kernel) (ctxS.pc.trans ctxT.pc.symm) (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have target : slot c.cpu 1 = slot d.cpu 1 := operand_public pub (.work 1)
  rw [hc, ← prep, ← ha, hd, ← target, ← pub.input, ← hb] at pathT
  refine ⟨_, _, _, ?_, .append firstS pathS, .append firstT pathT, rs, rt⟩
  rw [List.length_append, scanCount, List.length_append, ha, hb, observations_length]
  rfl

end Crypto.BlsFp2Sqrt.RISCV64
