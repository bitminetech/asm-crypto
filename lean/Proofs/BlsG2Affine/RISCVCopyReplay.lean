import Proofs.BlsG2Affine.RISCVCopy
import Proofs.BlsG2Affine.RISCVShort
import Proofs.BlsFp12Conjugate.RISCVPath

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append observations_length runDecoded run_append
  linear_run_pc run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants sized_phase_public)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment fragment_replay)
open Crypto.BlsFp2Add.RISCV64 (no_windows)
open Crypto.BlsFp12Conjugate (copied_outside copied_word)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyData copyControl copy_parts)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def copyStart (i : Fin 2) : Nat := if i = 0 then 70 else 106

def copyHead (i : Fin 2) : Nat := copyStart i + ((copySetup i).map Op.width).sum

def loopEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopEvents s n ++ observations copyLoop (runCopy s n)

def copyEvents (s : CPU) (i : Fin 2) :=
  observations (copySetup i) s ++ loopEvents (runDecoded (copySetup i) s) 12

def copyDone (s : CPU) (i : Fin 2) := runCopy (runDecoded (copySetup i) s) 12

theorem copy_checks (i : Fin 2) :
    checkFragment riscvInstructions (copyStart i) (copySetup i) = true ∧
    checkFragment riscvInstructions (copyHead i) copyData = true ∧
    checkFragment riscvInstructions (copyHead i + 8) copyControl = true := by
  fin_cases i <;> decide +kernel

private theorem setup_checked (i : Fin 2) : sizedPhaseChecked 112 [] [] (copySetup i) = true := by
  fin_cases i <;> decide +kernel

structure Setup (s t : CPU) (i : Fin 2) : Prop where
  src : source t = s.reg 2#5
  dst : target t = s.reg 9#5 + BitVec.ofNat 64 (96 * i.val)
  count : t.reg 7 = 12#64
  mem : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (((copySetup i).map Op.width).sum)

@[local simp] private theorem reg_projection (s : CPU) (pc : Addr) (m : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs m).reg r = s.reg r := rfl

@[local simp] private theorem reg_after_put (s : CPU) (pc : Addr) (m : Arm64.Memory)
    (w r : Reg) (v : BitVec 64) : (CPU.mk pc (s.put w v).regs m).reg r = (s.put w v).reg r := rfl

theorem setup_effect (s : CPU) (i : Fin 2) : Setup s (runDecoded (copySetup i) s) i := by
  have zero : s.reg 0#5 = 0#64 := rfl
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [copySetup, Crypto.BlsFp6Mul.RISCV64.move,
      Crypto.BlsFp6Mul.RISCV64.address, Crypto.Poly1305.RISCV64.scalar, source, target,
      runDecoded, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

theorem copy_effect {base : Addr} (c : Invocation base) (s : CPU) (i : Fin 2)
    (sp : s.reg 2#5 = (layout c.cpu).workBase) (out : s.reg 9#5 = (layout c.cpu).outputBase)
    (n : Nat) (fits : n ≤ 12) :
    CopyEffect (runDecoded (copySetup i) s) (runCopy (runDecoded (copySetup i) s) n) n := by
  have setup := setup_effect s i
  have src : source (runDecoded (copySetup i) s) = (Operand.temporary 0).address (layout c.cpu) := by
    simp [setup.src, sp, Operand.address, Operand.buffer, Operand.offset, Layout.region]
  have dst : target (runDecoded (copySetup i) s) = (Operand.output i).address (layout c.cpu) := by
    rw [setup.dst, out]; rfl
  exact copy_prefix_effect _ setup.count (dst ▸ (Operand.output i).valid (valid_layout c))
    (src ▸ (Operand.temporary 0).valid (valid_layout c))
    (.inr (dst ▸ src ▸ Operand.disjoint (valid_layout c) (by intro eq; cases eq))) n fits

theorem copy_run {base : Addr} (c : Invocation base) (s : CPU) (i : Fin 2)
    (ctx : Context c s) (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 (copyStart i))
    (sp : s.reg 2#5 = (layout c.cpu).workBase) (out : s.reg 9#5 = (layout c.cpu).outputBase) :
    Native c s (copyEvents s i) (copyDone s i) ∧ Context c (copyDone s i) := by
  let setupOps := copySetup i
  let q := runDecoded setupOps s
  have setup := setup_effect s i
  have sourceBase : source q = (Operand.temporary 0).address (layout c.cpu) := by
    simp [q, setupOps, setup.src, sp, Operand.address, Operand.offset, Operand.buffer, Layout.region]
  have targetBase : target q = (Operand.output i).address (layout c.cpu) := by
    rw [setup.dst, out]; rfl
  have setupForm := setup_checked i
  have head := fragment_replay (copy_checks i).1 pc (ctx.mapped.code .wrapper) (ctx.mapped.grants .wrapper)
    (no_windows setupForm)
  have atHead : q.pc = c.cpu.pc + BitVec.ofNat 64 (copyHead i) := by
    rw [setup.pc, pc, copyHead, BitVec.ofNat_add, BitVec.add_assoc]
  have loops (n : Nat) (fits : n ≤ 12) :
      Native c q (loopEvents q n) (runCopy q n) ∧ Context c (runCopy q n) := by
    induction n with
    | zero => exact ⟨.nil _, ctx.advance head⟩
    | succ n ih =>
      obtain ⟨earlier, context⟩ := ih (by omega)
      let mid := runCopy q n
      have advance := copy_effect c s i sp out n (by omega)
      have atLoop : mid.pc = c.cpu.pc + BitVec.ofNat 64 (copyHead i) := by
        rw [advance.pc, if_neg (by omega : n ≠ 12), atHead]
      have span : SizedWindows 8 [29] [30] mid := by
        constructor
        · intro r member off aligned room
          have rEq : r = 29#5 := by simpa using member
          subst r
          change (Access.read (source mid + BitVec.ofNat 64 off) .double).permitted _ = true
          rw [advance.src, sourceBase, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact read_operand c context (.temporary 0) (by decide) _ (by omega)
            (by change 8*n+off+8 ≤ 96; omega)
        · intro r member off aligned room
          have rEq : r = 30#5 := by simpa using member
          subst r
          change (Access.write (target mid + BitVec.ofNat 64 off) .double).permitted _ = true
          rw [advance.dst, targetBase, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact write_operand c context (.output i) (by intro eq; cases eq) _ (by omega)
            (by change 8*n+off+8 ≤ 96; omega)
      have data := fragment_replay (copy_checks i).2.1 atLoop (context.mapped.code .wrapper)
        (context.mapped.grants .wrapper)
        (sized_phase_grants span Crypto.BlsFp12Conjugate.RISCV64.copy_checks.2.2.1)
      have after := context.advance data
      have atControl : (runDecoded copyData mid).pc = c.cpu.pc + BitVec.ofNat 64 (copyHead i + 8) := by
        rw [linear_run_pc copyData mid (by decide +kernel), atLoop, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      have control := fragment_replay (copy_checks i).2.2 atControl (after.mapped.code .wrapper)
        (after.mapped.grants .wrapper) (no_windows Crypto.BlsFp12Conjugate.RISCV64.copy_checks.2.2.2)
      change _ ∧ Context c (runDecoded copyLoop mid)
      simp only [loopEvents, runCopy, copy_parts, run_append, observations_append]
      exact ⟨.append earlier (.append (.segment (i := .wrapper) context (by intro j h; cases h) data)
        (.segment (i := .wrapper) after (by intro j h; cases h) control)), after.advance control⟩
  obtain ⟨loop, after⟩ := loops 12 (by decide)
  exact ⟨.append (.segment (i := .wrapper) ctx (by intro r h; cases h) head) loop, after⟩

theorem copy_regs (s : CPU) (i : Fin 2) (r : Reg) (absent : r = 2 ∨ r ∈ AbiRegs) :
    (copyDone s i).reg r = s.reg r := by
  have kept (p : CPU) (ops : List Op) (safe : ops.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
      (runDecoded ops p).reg r = p.reg r :=
    run_keeps_register _ _ _ (fun op h => of_decide_eq_true (List.all_eq_true.mp safe op h))
  have body : copyLoop.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
    have finite : ∀ rr : Reg, rr = 2 ∨ rr ∈ AbiRegs →
        copyLoop.all (fun op => decide (op.registerTarget ≠ some rr)) = true := by decide +kernel
    exact finite r absent
  have start : (copySetup i).all (fun op => decide (op.registerTarget ≠ some r)) = true := by
    have finite : ∀ (j : Fin 2) (rr : Reg), rr = 2 ∨ rr ∈ AbiRegs →
      (copySetup j).all (fun op => decide (op.registerTarget ≠ some rr)) = true := by decide +kernel
    exact finite i r absent
  have loops (p : CPU) (n : Nat) : (runCopy p n).reg r = p.reg r := by
    induction n with
    | zero => rfl
    | succ n ih => exact (kept _ _ body).trans ih
  exact (loops _ _).trans (kept _ _ start)

private theorem word_public {u v : CPU} (pc : u.pc = v.pc)
    (src : source u = source v) (dst : target u = target v) :
    observations copyLoop u = observations copyLoop v := by
  have checks := Crypto.BlsFp12Conjugate.RISCV64.copy_checks
  have head := sized_phase_public checks.2.2.1 (by decide +kernel) pc (by
    intro r h
    change r ∈ ([29,30] : List Reg) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact src
    · exact dst)
  have after : (runDecoded copyData u).pc = (runDecoded copyData v).pc := by
    rw [linear_run_pc copyData u (by decide +kernel), linear_run_pc copyData v (by decide +kernel), pc]
  have tail := sized_phase_public checks.2.2.2 (by decide +kernel) after (by intro _ h; exact False.elim (List.not_mem_nil h))
  change observations Crypto.BlsFp12Conjugate.RISCV64.copyLoop u =
    observations Crypto.BlsFp12Conjugate.RISCV64.copyLoop v
  rw [copy_parts, observations_append, observations_append]
  exact congrArg₂ List.append head tail

theorem copy_public {base : Addr} (c d : Invocation base) {s t : CPU} (i : Fin 2)
    (pc : s.pc = t.pc) (same : layout c.cpu = layout d.cpu)
    (sp : s.reg 2#5 = (layout c.cpu).workBase) (tp : t.reg 2#5 = (layout d.cpu).workBase)
    (dst : s.reg 9#5 = (layout c.cpu).outputBase) (tdst : t.reg 9#5 = (layout d.cpu).outputBase) :
    copyEvents s i = copyEvents t i := by
  have u := setup_effect s i
  have v := setup_effect t i
  have setupForm := setup_checked i
  have p := sized_phase_public setupForm (by fin_cases i <;> decide +kernel) pc (by intro _ h; exact False.elim (List.not_mem_nil h))
  rw [copyEvents, copyEvents, p]
  congr 1
  have loop (n : Nat) (fits : n ≤ 12) :
      loopEvents (runDecoded (copySetup i) s) n = loopEvents (runDecoded (copySetup i) t) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have left := copy_effect c s i sp dst n (by omega)
      have right := copy_effect d t i tp tdst n (by omega)
      have last := word_public (u := runCopy (runDecoded (copySetup i) s) n)
        (v := runCopy (runDecoded (copySetup i) t) n) (by rw [left.pc, right.pc, u.pc, v.pc, pc])
        (by rw [left.src, right.src, u.src, v.src, sp, tp, same])
        (by rw [left.dst, right.dst, u.dst, v.dst, dst, tdst, same])
      exact congrArg₂ List.append (ih (by omega)) last
  exact loop 12 (by decide)

theorem copy_length (s : CPU) (i : Fin 2) : (copyEvents s i).length = 75 := by
  have loops (q : CPU) (n : Nat) : (loopEvents q n).length = 6*n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopEvents, List.length_append, observations_length, ih]; rfl
  rw [copyEvents, List.length_append, observations_length, loops]
  rfl

attribute [local irreducible] Crypto.BlsFp12Conjugate.copyWords

private theorem copy_value (m : Arm64.Memory) (l : Layout) (i : Fin 2) :
    read l (Crypto.BlsFp12Conjugate.copyWords m ((Operand.output i).address l) ((Operand.temporary 0).address l) 12)
      (.output i) = read l m (.temporary 0) := by
  let dst := (Operand.output i).address l
  let src := (Operand.temporary 0).address l
  let out := Crypto.BlsFp12Conjugate.copyWords m dst src 12
  have word (j : Nat) (fit : j < 12) := copied_word m dst src 12 j fit (by decide)
  have zero : out.read64 dst = m.read64 src := by
    simpa only [Nat.mul_zero, (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] using word 0 (by decide)
  have w1 : out.read64 (dst + 8#64) = m.read64 (src + 8#64) := word 1 (by decide)
  have w2 : out.read64 (dst + 16#64) = m.read64 (src + 16#64) := word 2 (by decide)
  have w3 : out.read64 (dst + 24#64) = m.read64 (src + 24#64) := word 3 (by decide)
  have w4 : out.read64 (dst + 32#64) = m.read64 (src + 32#64) := word 4 (by decide)
  have w5 : out.read64 (dst + 40#64) = m.read64 (src + 40#64) := word 5 (by decide)
  have w6 : out.read64 (dst + 48#64) = m.read64 (src + 48#64) := word 6 (by decide)
  have w7 : out.read64 (dst + (48#64 + 8#64)) = m.read64 (src + (48#64 + 8#64)) := word 7 (by decide)
  have w8 : out.read64 (dst + (48#64 + 16#64)) = m.read64 (src + (48#64 + 16#64)) := word 8 (by decide)
  have w9 : out.read64 (dst + (48#64 + 24#64)) = m.read64 (src + (48#64 + 24#64)) := word 9 (by decide)
  have w10 : out.read64 (dst + (48#64 + 32#64)) = m.read64 (src + (48#64 + 32#64)) := word 10 (by decide)
  have w11 : out.read64 (dst + (48#64 + 40#64)) = m.read64 (src + (48#64 + 40#64)) := word 11 (by decide)
  have low : Crypto.BlsFpMul.RISCV64.readLimbs out dst = Crypto.BlsFpMul.RISCV64.readLimbs m src := by
    simp only [Crypto.BlsFpMul.RISCV64.readLimbs, zero, w1, w2, w3, w4, w5]
  have high : Crypto.BlsFpMul.RISCV64.readLimbs out (dst + 48#64) =
      Crypto.BlsFpMul.RISCV64.readLimbs m (src + 48#64) := by
    simp only [Crypto.BlsFpMul.RISCV64.readLimbs, BitVec.add_assoc, w6, w7, w8, w9, w10, w11]
  exact Prod.ext (congrArg Crypto.BlsFpNeg.Words.value low) (congrArg Crypto.BlsFpNeg.Words.value high)

theorem append_copy {base : Addr} {c : Invocation base} {s t : CPU} {op : Operation} {ev : List (List Access)}
    (i : Fin 2) (child : ShortResult c s t ⟨.output i, op⟩ ev)
    (pc : t.pc = c.cpu.pc + BitVec.ofNat 64 (copyStart i))
    (sp : t.reg 2#5 = (layout c.cpu).workBase) (dst : t.reg 9#5 = (layout c.cpu).outputBase) :
    ChildResult c s (copyDone t i) ⟨.output i, op⟩ (ev ++ copyEvents t i) := by
  have run := copy_effect c t i sp dst 12 (by decide)
  have setup := setup_effect t i
  have memory : (copyDone t i).mem = Crypto.BlsFp12Conjugate.copyWords t.mem
      ((Operand.output i).address (layout c.cpu)) ((Operand.temporary 0).address (layout c.cpu)) 12 := by
    rw [copyDone, run.memory, setup.mem, setup.src, setup.dst, sp, dst]
    simp [Operand.address, Operand.buffer, Operand.offset, Layout.region]
  have frame (p : Addr) (away : ¬((Operand.output i).area (layout c.cpu)).Contains p) :
      (copyDone t i).mem.cells p = t.mem.cells p := by
    rw [memory]
    exact copied_outside _ ((Operand.output i).address (layout c.cpu)) _ 12 ((Operand.output i).valid (valid_layout c)) p away
  have keeps (operand : Operand) (apart : operand ≠ .output i) :
      read (layout c.cpu) (copyDone t i).mem operand = read (layout c.cpu) t.mem operand := by
    apply preserved_read (s := t) (t := copyDone t i) (valid_layout c) apart.symm
    exact fun p _ away => frame p away
  obtain ⟨path, ctx⟩ := copy_run c t i child.context pc sp dst
  refine ⟨.append child.path path, ctx, ⟨?_, (keeps (.temporary 0) (by intro eq; cases eq)).trans child.value, ?_⟩,
    fun p nc no nd => (frame p no).trans (child.outside p nc nd), ?_,
    (copy_regs t i _ (.inl rfl)).trans child.stack,
    fun r h => (copy_regs t i r (.inr h)).trans (child.kept r h)⟩
  · rw [memory, copy_value]
    exact child.value
  · intro operand ho hd
    exact (keeps operand ho).trans (preserved_read (valid_layout c) hd.symm child.outside)
  · rw [copyDone, run.pc, if_pos rfl, setup.pc, child.returns, BitVec.add_assoc, ← BitVec.ofNat_add]
    fin_cases i <;> rfl

end Crypto.BlsG2Affine.RISCV64
