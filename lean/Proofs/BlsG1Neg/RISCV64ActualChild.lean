import Proofs.BlsG1Neg.RISCV64ActualInput

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords entryMoves)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (fullCode writeResult)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside words_from_cells pointAt)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

def called (s : CPU) := call.step (prepared s)
def afterFp (s : CPU) := execute fullCode (called s)

theorem Invocation.called_effect {base : Addr} (c : Invocation base) :
    called c.cpu = {(prepared c.cpu).put 1#5 (resume base) with pc := calleeBase base} := by
  unfold called
  have site : (prepared c.cpu).pc = callPC base := by rw [prepared_pc, c.pc]; rfl
  change {(prepared c.cpu).put 1#5 ((prepared c.cpu).pc + 4#64) with
    pc := (prepared c.cpu).pc + BitVec.ofInt 64 (44592 - 116)} = _
  rw [site, resume_pc]
  have target : callPC base + BitVec.ofInt 64 (44592 - 116) = calleeBase base := by
    simpa using callee_address base
  rw [target]

private theorem call_registers (s : CPU) (whereTo whereBack : Addr) :
    let out := {s.put 1#5 whereBack with pc := whereTo}
    out.reg 1#5 = whereBack ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 ∧ out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [CPU.reg, CPU.put]

private theorem call_memory (s : CPU) (dest back : Addr) : ({s.put 1#5 back with pc := dest} : CPU).mem = s.mem := rfl
private theorem call_pc (s : CPU) (dest back : Addr) : ({s.put 1#5 back with pc := dest} : CPU).pc = dest := rfl

structure Ready {base : Addr} (c : Invocation base) : Prop where
  link : (called c.cpu).reg 1#5 = resume base
  source : (called c.cpu).reg 10#5 = frameBase c.cpu
  destination : (called c.cpu).reg 11#5 = coordinate (destination c.cpu) 1
  stack : (called c.cpu).reg 2#5 = frameBase c.cpu
  pc : (called c.cpu).pc = calleeBase base
  memory : (called c.cpu).mem = (prepared c.cpu).mem
  input : memoryWords (called c.cpu) ((called c.cpu).reg 10#5) = memoryWords c.cpu (coordinate (Crypto.BlsG1Neg.RISCV64Actual.source c.cpu) 1)
  constant : memoryWords (called c.cpu) (poolRegion base).base = Crypto.BlsFpNeg.modulusWords
  canonical : (memoryWords (called c.cpu) ((called c.cpu).reg 10#5)).value < Crypto.BlsFpNeg.modulus

attribute [local irreducible] prepared called
set_option maxRecDepth 8192 in
theorem Invocation.ready {base : Addr} (c : Invocation base) : Ready c := by
  have regs := call_registers (prepared c.cpu) (calleeBase base) (resume base)
  obtain ⟨src, dst, sp⟩ := prepared_registers c.cpu
  have link : (called c.cpu).reg 1#5 = resume base := (congrArg (fun s : CPU => s.reg 1#5) c.called_effect).trans regs.1
  have input : (called c.cpu).reg 10#5 = frameBase c.cpu := (congrArg (fun s : CPU => s.reg 10#5) c.called_effect).trans (regs.2.1.trans src)
  have output : (called c.cpu).reg 11#5 = coordinate (destination c.cpu) 1 :=
    (congrArg (fun s : CPU => s.reg 11#5) c.called_effect).trans (regs.2.2.1.trans dst)
  have stack : (called c.cpu).reg 2#5 = frameBase c.cpu := (congrArg (fun s : CPU => s.reg 2#5) c.called_effect).trans (regs.2.2.2.trans sp)
  have memory : (called c.cpu).mem = (prepared c.cpu).mem := (congrArg CPU.mem c.called_effect).trans (call_memory _ _ _)
  have pc : (called c.cpu).pc = calleeBase base := (congrArg CPU.pc c.called_effect).trans (call_pc _ _ _)
  have y : memoryWords (called c.cpu) ((called c.cpu).reg 10#5) = memoryWords c.cpu (coordinate (Crypto.BlsG1Neg.RISCV64Actual.source c.cpu) 1) := by
    rw [input]
    change Crypto.BlsFpNeg.ARM64.readWords (called c.cpu).mem (frameBase c.cpu) = _
    rw [memory]
    exact c.input_staged
  refine ⟨link, input, output, stack, pc, memory, y, ?_, ?_⟩
  · rw [← c.pool]
    change Crypto.BlsFpNeg.ARM64.readWords (called c.cpu).mem (poolRegion base).base = _
    rw [memory]
    apply words_from_cells c.poolExtent
    intro p h
    exact c.prepared_shared (.inr (.inr (.inl h)))
  · rw [y]
    have valid := c.point.2.1
    unfold Crypto.BlsFpNeg.Valid at valid
    rw [pointAt, Crypto.BlsFpNeg.ofLE_words] at valid
    exact valid


private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (safe : ∀ op ∈ ops, op.target ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change (execute tail (op.step s)).reg r = s.reg r
    exact (ih _ (fun i hit => safe i (List.mem_cons_of_mem _ hit))).trans
      (op.keeps_register s r (safe op List.mem_cons_self))

theorem child_keeps_stack (s : CPU) : (execute fullCode s).reg 2#5 = s.reg 2#5 := by
  apply execute_keeps
  intro op h
  have check : (fullCode.all (fun op => decide (op.target ≠ some (2#5)))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check op h)

set_option maxRecDepth 8192 in
theorem Invocation.childSerial {base : Addr} (c : Invocation base) :
    let input := memoryWords c.cpu (coordinate (Crypto.BlsG1Neg.RISCV64Actual.source c.cpu) 1)
    let out := afterFp c.cpu
    out.mem = writeResult (prepared c.cpu).mem (coordinate (destination c.cpu) 1) (Crypto.BlsFpNeg.negateWords input) ∧
      out.pc = resume base ∧ out.reg 2#5 = frameBase c.cpu ∧ out.reg 10#5 = 0#64 ∧
      (Crypto.BlsFpNeg.negateWords input).value = Crypto.BlsFpNeg.ethlibReference input.bytes := by
  have r := c.ready
  obtain ⟨dst, _, _, _, mem, pc⟩ := Crypto.BlsFpNeg.RISCV64.Standard.prefix_effect (called c.cpu)
  have poolAddress : (execute entryMoves (called c.cpu)).pc + BitVec.ofNat 64 Crypto.BlsFpNeg.RISCV64.Standard.riscvModulusOffset = (poolRegion base).base := by
    rw [pc, r.pc]
    simp [poolRegion, Crypto.BlsFpNeg.RISCV64.Standard.Actual.modulusRegion,
      Crypto.BlsFpNeg.RISCV64.Standard.Actual.entryConstantAddr,
      Crypto.BlsFpNeg.RISCV64.Standard.riscvModulusOffset, Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, BitVec.add_assoc]
  have pool : memoryWords (execute entryMoves (called c.cpu)) ((execute entryMoves (called c.cpu)).pc +
      BitVec.ofNat 64 Crypto.BlsFpNeg.RISCV64.Standard.riscvModulusOffset) = Crypto.BlsFpNeg.modulusWords := by
    rw [poolAddress]
    change Crypto.BlsFpNeg.ARM64.readWords (execute entryMoves (called c.cpu)).mem _ = _
    rw [mem]
    exact r.constant
  have dstValid : (Region.mk ((execute entryMoves (called c.cpu)).reg 10#5) 48).Valid := by
    rw [dst, r.destination]
    exact coordinate_valid c.outputExtent 1
  have separate : (Region.mk ((execute entryMoves (called c.cpu)).reg 10#5) 48).Disjoint
      (Region.mk ((execute entryMoves (called c.cpu)).pc + BitVec.ofNat 64 Crypto.BlsFpNeg.RISCV64.Standard.riscvModulusOffset) 48) := by
    rw [dst, r.destination, poolAddress]
    intro p both
    apply c.separation p (.inr (.inr (.inl both.2)))
    exact .inl (coordinate_inside c.outputExtent 1 both.1)
  have core := Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_serial (called c.cpu) pool r.canonical dstValid
    (by rw [poolAddress]; exact c.poolExtent) separate
  have aligned : (resume base).toNat % 2 = 0 := by
    have h := c.baseAligned
    simp [resume, callPC, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod]
    omega
  have ret := Crypto.Poly1305.RISCV64.align_link (resume base) aligned
  change (execute fullCode (called c.cpu)).mem = _ ∧ _
  rw [core.1, r.memory, r.destination, r.input]
  refine ⟨rfl, ?_, (child_keeps_stack _).trans r.stack, core.2.2.1, ?_⟩
  · change (execute fullCode (called c.cpu)).pc = _
    rw [core.2.1, r.link, ret]
  · simpa only [r.input] using core.2.2.2

#print axioms Invocation.childSerial
#print axioms Invocation.ready
end Crypto.BlsG1Neg.RISCV64Actual
