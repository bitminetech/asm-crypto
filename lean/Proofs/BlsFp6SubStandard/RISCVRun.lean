import Proofs.BlsFp6SubStandard.RISCVInvocation
import Proofs.BlsFp2SubStandard.RISCVTrace

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access reg_put)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations linear_run_pc run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp2SubStandard.RISCV64 (enter leave entered returned frameBase frameWord no_windows)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

structure Positioned (s : CPU) (i : Fin 3) (t : CPU) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (callOffset i)
  sp : t.reg 2#5 = (upper s).base
  a : t.reg 10#5 = (lane (left s) i).base
  b : t.reg 11#5 = (lane (right s) i).base
  out : t.reg 12#5 = (lane (destination s) i).base

structure Pointers (s t : CPU) : Prop where
  a : t.reg 9#5 = (left s).base
  b : t.reg 18#5 = (right s).base
  out : t.reg 19#5 = (destination s).base

theorem entered_position (s : CPU) : Positioned s 0 (entered s) := by
  have a := Crypto.BlsFp2SubStandard.RISCV64.entry_pc s
  refine ⟨a, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entered, frameBase, upper_base, lane, offset,
      Crypto.HMACSHA256.regionSlice, left, right, destination, reg_put, Crypto.RISCV64.CPU.advance,
      Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

theorem entered_pointers (s : CPU) : Pointers s (entered s) := by
  constructor <;> simp (config := {decide := true}) [entered, left, right, destination, reg_put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

theorem invoke_ready {s t : CPU} {i : Fin 3} (p : Positioned s i t) : Ready s i (invoked s.pc i t) := by
  refine ⟨rfl, branch_link _ _ _, (branch_preserves_reg _ _ _ _ (by decide)).trans p.sp, ?_, ?_, ?_⟩
  · exact by unfold Crypto.BlsFp2SubStandard.RISCV64.left; rw [branch_preserves_reg _ _ _ _ (by decide), p.a]; rfl
  · exact by unfold Crypto.BlsFp2SubStandard.RISCV64.right; rw [branch_preserves_reg _ _ _ _ (by decide), p.b]; rfl
  · exact by unfold Crypto.BlsFp2SubStandard.RISCV64.destination; rw [branch_preserves_reg _ _ _ _ (by decide), p.out]; rfl

theorem invoke_pointers {s t : CPU} (i : Fin 3) (p : Pointers s t) : Pointers s (invoked s.pc i t) :=
  ⟨(branch_preserves_reg _ _ _ _ (by decide)).trans p.a,
    (branch_preserves_reg _ _ _ _ (by decide)).trans p.b,
    (branch_preserves_reg _ _ _ _ (by decide)).trans p.out⟩

theorem entry_unchanged {base : Addr} (c : Resources base) {p : Addr}
    (away : ¬ (upper c.cpu).Contains p) : (entered c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have disjoint : 32 ≤ (p - (upper c.cpu).base).toNat :=
    caller_outside_delta _ (Crypto.HMACSHA256.regionSlice_valid _ 32 32 c.stackReadable.extent
      (by change 64 ≤ 64; decide)) p away
  rw [upper_base] at disjoint
  exact writeWords_outside c.cpu.mem (frameBase c.cpu) (frameWord c.cpu) 4 p disjoint

theorem entry_inputs {base : Addr} (c : Resources base) : Inputs c.cpu (entered c.cpu) := by
  have inside p : (upper c.cpu).Contains p → (stack c.cpu).Contains p :=
    regionSlice_inside _ 32 32 c.stackReadable.extent (by change 64 ≤ 64; decide) p
  exact ⟨fun p hit => entry_unchanged c (fun h => c.stackSepLeft p ⟨inside p h,hit⟩),
    fun p hit => entry_unchanged c (fun h => c.stackSepRight p ⟨inside p h,hit⟩),
    fun p hit => entry_unchanged c (fun h => c.stackSepTable p ⟨inside p h,hit⟩)⟩

abbrev native := Crypto.BlsFp2SubStandard.RISCV64.native
abbrev childTrace := Crypto.BlsFp2SubStandard.RISCV64.trace
abbrev saved := Crypto.BlsFp2SubStandard.RISCV64.saved

theorem child_effect {base : Addr} (c : Resources base) {i s events}
    (prior : Path c.cpu c.cpu events s) (ready : Ready c.cpu i s) (inputs : Inputs c.cpu s) :
    Path c.cpu s (childTrace s) (native s) ∧
      Crypto.BlsFp2SubStandard.RISCV64.SerialResult s (native s) := by
  let r := child_resources c prior ready inputs
  exact ⟨child_path ready.pc (Crypto.BlsFp2SubStandard.RISCV64.native_path r),
    Crypto.BlsFp2SubStandard.RISCV64.serial_result r⟩

theorem child_keeps {base : Addr} {c : Resources base} {i s} (ready : Ready c.cpu i s)
    (effect : Crypto.BlsFp2SubStandard.RISCV64.SerialResult s (native s)) {p : Addr}
    (stack : ¬ (lower c.cpu).Contains p) (out : ¬ (lane (destination c.cpu) i).Contains p) :
    (native s).mem.cells p = s.mem.cells p :=
  effect.unchanged p (fun h => h.elim (fun hit => stack (stack_shape ready ▸ hit)) (fun hit => out (ready.out ▸ hit)))

theorem child_inputs {base : Addr} (c : Resources base) {i s} (ready : Ready c.cpu i s)
    (effect : Crypto.BlsFp2SubStandard.RISCV64.SerialResult s (native s)) (inputs : Inputs c.cpu s) :
    Inputs c.cpu (native s) := by
  have inside p : (lower c.cpu).Contains p → (stack c.cpu).Contains p :=
    regionSlice_inside _ 0 32 c.stackReadable.extent (by change 32 ≤ 64; decide) p
  have out p : (lane (destination c.cpu) i).Contains p → (destination c.cpu).Contains p :=
    lane_inside rfl c.outExtent i
  exact ⟨fun p hit => (child_keeps ready effect
      (fun h => c.stackSepLeft p ⟨inside p h,hit⟩) (fun h => c.outSepLeft p ⟨out p h,hit⟩)).trans (inputs.left p hit),
    fun p hit => (child_keeps ready effect
      (fun h => c.stackSepRight p ⟨inside p h,hit⟩) (fun h => c.outSepRight p ⟨out p h,hit⟩)).trans (inputs.right p hit),
    fun p hit => (child_keeps ready effect
      (fun h => c.stackSepTable p ⟨inside p h,hit⟩) (fun h => c.outSepTable p ⟨out p h,hit⟩)).trans (inputs.pool p hit)⟩

theorem child_pointers {s t : CPU} (inPtr : Pointers s t)
    (effect : Crypto.BlsFp2SubStandard.RISCV64.SerialResult t (native t)) : Pointers s (native t) :=
  ⟨(effect.registers 9 (by decide)).trans inPtr.a,
    (effect.registers 18 (by decide)).trans inPtr.b,
    (effect.registers 19 (by decide)).trans inPtr.out⟩

def expansion (i : Fin 3) (t : CPU) := runDecoded (args (BitVec.ofNat 64 (offset i))) t

theorem expansion_facts (i : Fin 3) (t : CPU) :
    (expansion i t).mem = t.mem ∧ (expansion i t).pc = t.pc + 12#64 ∧
      (expansion i t).reg 2#5 = t.reg 2#5 ∧
      (expansion i t).reg 10#5 = t.reg 9#5 + BitVec.ofNat 64 (offset i) ∧
      (expansion i t).reg 11#5 = t.reg 18#5 + BitVec.ofNat 64 (offset i) ∧
      (expansion i t).reg 12#5 = t.reg 19#5 + BitVec.ofNat 64 (offset i) := by
  simp (config := {decide := true}) [expansion, args, runDecoded, Crypto.Poly1305.RISCV64.scalar,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

theorem expansion_keeps (i : Fin 3) (t : CPU) (r : Reg) (away : r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5) :
    (expansion i t).reg r = t.reg r := by
  apply run_keeps_register
  have checked : (args (BitVec.ofNat 64 (offset i))).all (fun op => op.registerTarget.all
      (fun q => [10#5, 11#5, 12#5].contains q)) = true := by fin_cases i <;> decide +kernel
  intro op member hit
  have included := List.all_eq_true.mp checked op member
  rw [hit, Option.all_some] at included
  simp [away.1, away.2.1, away.2.2] at included

def nextOffset (i : Fin 3) : Nat := if i = 1 then 20 else 36

theorem cross_path {s t : CPU} (i : Fin 3) (notFirst : i ≠ 0) (placed : Placed s t)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (nextOffset i)) :
    Path s t (observations (args (BitVec.ofNat 64 (offset i))) t) (expansion i t) := by
  have check : checkFragment Image.riscvInstructions (nextOffset i)
      (args (BitVec.ofNat 64 (offset i))) = true := by
    fin_cases i
    · exact (notFirst rfl).elim
    · decide +kernel
    · decide +kernel
  have quiet : sizedPhaseChecked 32 [] [] (args (BitVec.ofNat 64 (offset i))) = true := by
    fin_cases i <;> decide +kernel
  exact Path.one placed .caller check pc (no_windows quiet)

theorem cross_position {s t : CPU} (i : Fin 3) (notFirst : i ≠ 0)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (nextOffset i))
    (sp : t.reg 2#5 = (upper s).base) (p : Pointers s t) :
    Positioned s i (expansion i t) := by
  have facts := expansion_facts i t
  refine ⟨?_, facts.2.2.1.trans sp, ?_, ?_, ?_⟩
  · rw [facts.2.1, pc, BitVec.add_assoc]
    fin_cases i
    · exact (notFirst rfl).elim
    · rfl
    · rfl
  · rw [facts.2.2.2.1, p.a]; rfl
  · rw [facts.2.2.2.2.1, p.b]; rfl
  · rw [facts.2.2.2.2.2, p.out]; rfl

theorem cross_inputs (i : Fin 3) {s t : CPU} (input : Inputs s t) :
    Inputs s (invoked s.pc i (expansion i t)) := by
  have mem : (invoked s.pc i (expansion i t)).mem = t.mem := by
    change ((expansion i t).put 1#5 (resume s.pc i)).mem = _
    rw [Crypto.RISCV64.memory_put, (expansion_facts i t).1]
  constructor <;> intro p hit <;> rw [mem]
  · exact input.left p hit
  · exact input.right p hit
  · exact input.pool p hit

theorem cross_pointers (i : Fin 3) {s t : CPU} (p : Pointers s t) :
    Pointers s (invoked s.pc i (expansion i t)) :=
  invoke_pointers i ⟨(expansion_keeps i t _ (by decide)).trans p.a,
    (expansion_keeps i t _ (by decide)).trans p.b, (expansion_keeps i t _ (by decide)).trans p.out⟩

end Crypto.BlsFp6SubStandard.RISCV64
