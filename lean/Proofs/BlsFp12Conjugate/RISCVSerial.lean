import Proofs.BlsFp12Conjugate.RISCVCallee

namespace Crypto.BlsFp12Conjugate.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_core run_keeps_register)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_pc caller_return_stack caller_return_slot
  caller_return_memory frameSlotAddress savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.BlsFp6NegStandard.RISCV64 (Fixed preserves_fixed)

set_option maxRecDepth 18000

def afterNeg (s : CPU) := Crypto.BlsFp6NegStandard.RISCV64.fullRun (child s)
def complete (s : CPU) := runDecoded ((callerLeave 0).map Op.core) (afterNeg s)

abbrev Fp6Outcome := Crypto.BlsFp6NegStandard.RISCV64.Outcome

theorem after_neg (s : CPU) (ready : CalleeReady s) : Fp6Outcome (child s) (afterNeg s) :=
  Crypto.BlsFp6NegStandard.RISCV64.serial _ ready.boundary

attribute [local irreducible] afterNeg child

theorem after_pc (s : CPU) (p : Prepared s) (done : Fp6Outcome (child s) (afterNeg s)) :
    (afterNeg s).pc = s.pc + 70#64 :=
  done.pc.trans (child_link s p)

theorem after_stack (s : CPU) (p : Prepared s) (done : Fp6Outcome (child s) (afterNeg s)) :
    (afterNeg s).reg 2#5 = savedBase s :=
  done.stack.trans ((child_reg s _ (by decide)).trans p.stack)

theorem keeps_byte (s : CPU) (ready : CalleeReady s) (done : Fp6Outcome (child s) (afterNeg s))
    (p : Addr) (noHigh : ¬(high (output s)).Contains p) (noStack : ¬(nestedStack s).Contains p) :
    (afterNeg s).mem.cells p = (child s).mem.cells p := by
  apply done.frame p
  · rwa [ready.target]
  · rwa [ready.stack]

set_option maxHeartbeats 6000000 in
private theorem saved_word (s : CPU) (b : Boundary s) (p : Prepared s) (ready : CalleeReady s)
    (done : Fp6Outcome (child s) (afterNeg s)) (i : Fin 13) :
    (afterNeg s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  suffices same : (afterNeg s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (frameMemory s).read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) by
    have word := writeWords_word s.mem (savedBase s) (fun k => s.reg (frameSlot k).register) 13 i.val i.isLt (by decide)
    exact same.trans word
  apply read64_eq_of_cells _
  intro (j : Fin 8)
  let addr := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have held : (outerFrame s).Contains addr := by
    change (outerFrame s).Contains (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
    rw [← outer_addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have within : 8 * i.val + j.val < 112 := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    exact caller_region_contains_offset _ (outer_valid s b) _ within
  have apart := slices_disjoint (stack s) 0 224 224 112 b.stackValid
    (by decide) (by change 224+112 ≤ 336; decide) (by decide) (by decide)
  have noDst : ¬(destination s).Contains addr := fun hit => b.stackOutput addr ⟨outer_inside s b held, hit⟩
  have kept := keeps_byte s ready done addr (fun hit => noDst (held_high b.outputValid hit))
    (fun hit => apart addr ⟨hit, held⟩)
  have copy := copied_outside (frameMemory s) (output s) (input s) 36 (low_valid b.outputValid)
    addr (fun hit => noDst (held_low hit))
  have middle : (child s).mem.cells addr = (frameMemory s).cells addr :=
    (congrArg (fun m : Arm64.Memory => m.cells addr) (child_mem s p)).trans copy
  exact kept.trans middle

private theorem copy_fixed (s : CPU) (n : Nat) : Fixed s (runCopy s n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro r base
    exact (preserves_fixed copyLoop (by decide +kernel) (runCopy s n) r base).trans (ih r base)

structure SerialABI (s : CPU) : Prop where
  fixed : Fixed s (complete s)
  statusCode : (complete s).reg 10#5 = 0#64
  pc : (complete s).pc = s.reg 1#5
  stack : (complete s).reg 2#5 = s.reg 2#5
  memory : (complete s).mem = (afterNeg s).mem
  saved : ∀ i : Fin 13, (complete s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

set_option maxHeartbeats 2500000 in
theorem serial_abi (s : CPU) (b : Boundary s) (p : Prepared s) (ready : CalleeReady s)
    (done : Fp6Outcome (child s) (afterNeg s)) : SerialABI s := by
  have epilogue : complete s = Crypto.Poly1305.RISCV64.execute (callerLeave 0) (afterNeg s) := run_core _ _
  have sp := after_stack s p done
  constructor
  · intro r fixed
    have first := preserves_fixed prepare (by decide +kernel) s r fixed
    have copiedFixed := copy_fixed (entered s) 36 r fixed
    have args := preserves_fixed highArgs (by decide +kernel) (copied s) r fixed
    have last := preserves_fixed ((callerLeave 0).map Op.core) (by decide +kernel) (afterNeg s) r fixed
    change (entered s).reg r = s.reg r at first
    change (copied s).reg r = (entered s).reg r at copiedFixed
    change (prepared s).reg r = (copied s).reg r at args
    have jump := child_reg s r (by
      intro equal
      subst r
      simp at fixed)
    change (complete s).reg r = (afterNeg s).reg r at last
    exact last.trans ((done.fixed r fixed).trans (jump.trans (args.trans (copiedFixed.trans first))))
  · have keeps : (complete s).reg 10#5 = (afterNeg s).reg 10#5 := by
      unfold complete
      apply run_keeps_register
      have checked : ((callerLeave 0).map Op.core).all
          (fun op => op.registerTarget.all (· != 10#5)) = true := by decide +kernel
      intro op member target
      have ok := List.all_eq_true.mp checked op member
      rw [target] at ok
      exact of_decide_eq_true ok
    exact keeps.trans done.statusCode
  · rw [epilogue, caller_return_pc, sp, BitVec.add_zero]
    have link := saved_word s b p ready done ⟨0, by decide⟩
    change (afterNeg s).mem.read64 (savedBase s + 0#64) = s.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    apply Crypto.HMACSHA256.RISCV64.aligned_link
    exact b.evenLink
  · rw [epilogue, caller_return_stack, sp]
    exact BitVec.sub_add_cancel _ _
  · rw [epilogue, caller_return_memory]
  · intro i
    have member : frameSlot i.val ∈ frameSlots := by
      rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel]
      exact List.mem_map.mpr ⟨_, List.mem_range.mpr i.isLt, rfl⟩
    rw [epilogue, caller_return_slot _ _ _ member, frameSlotAddress, savedOffset, sp, frameSlot_index i]
    simpa only [Nat.zero_add] using saved_word s b p ready done i

end Crypto.BlsFp12Conjugate.RISCV64
