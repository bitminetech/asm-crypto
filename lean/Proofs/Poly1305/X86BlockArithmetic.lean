import Proofs.Poly1305.X86BlockTail

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

def workTargets : Op → Option (List GPR)
  | .mov .q (.reg r false) src => if src.locked then none else some [r]
  | .bin .add .q (.reg r false) src | .bin .adc .q (.reg r false) src =>
    if src.locked then none else some [r]
  | .bin .and .q (.reg r false) (.imm _) => some [r]
  | .shift .shr .q (.reg r false) (.imm8 2#8) => some [r]
  | .muldiv .mul .q (.reg _ false) => some [.rax, .rdx]
  | .imulr .q r (.reg _ false) none => some [r]
  | _ => none

structure ArithmeticEffect (i : Instr) (s : Cpu) (writes : List GPR) : Prop where
  pc : (step i s).rip = s.rip + BitVec.ofNat 64 i.len
  memory : (step i s).mem = s.mem
  live : (step i s).ms = none
  regs : ∀ r, r ∉ writes → (step i s).regs.get r = s.regs.get r

macro "work_effect" : tactic => `(tactic|
  constructor <;>
    (try intro r h) <;>
    simp_all (config := {decide := true}) [X86.step, Op.lockIllegal, Cpu.stopped, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setMdPair, Cpu.getReg, Cpu.undefBit,
      wellFormed2, Operand.isMem, imulrEncodable, Regs.get_set_ne, Ne.symm])

set_option maxHeartbeats 4400000 in
theorem arithmetic_step (i : Instr) (s : Cpu) (writes : List GPR) (live : s.ms = none)
    (chosen : workTargets i.op = some writes) : ArithmeticEffect i s writes := by
  obtain ⟨op, len⟩ := i
  change workTargets op = _ at chosen
  unfold workTargets at chosen
  split at chosen
  next dst src =>
    by_cases safe : src.locked = true
    · simp [safe] at chosen
    · simp [safe] at chosen
      subst writes
      work_effect
  next dst src =>
    by_cases safe : src.locked = true
    · simp [safe] at chosen
    · simp [safe] at chosen
      subst writes
      work_effect
  next dst src =>
    by_cases safe : src.locked = true
    · simp [safe] at chosen
    · simp [safe] at chosen
      subst writes
      work_effect
  all_goals
    first | contradiction | (injection chosen with eq; subst writes; work_effect)

local instance : LawfulBEq GPR where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h
  rfl := by intro a; cases a <;> rfl

def workAllowed (regs : List GPR) (i : Instr) : Bool :=
  match workTargets i.op with
  | some writes => regs.all fun r => !writes.contains r
  | none => false

theorem arithmetic_frame (ops : List Instr) (s : Cpu) (live : s.ms = none) (kept : List GPR)
    (checked : ops.all (workAllowed kept) = true) :
    let out := execute ops s
    out.ms = none ∧ out.mem = s.mem ∧ out.rip = s.rip + BitVec.ofNat 64 ((ops.map Instr.len).sum) ∧
      ∀ r ∈ kept, out.regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => simp [execute, live]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    obtain ⟨front, back⟩ := checked
    unfold workAllowed at front
    split at front
    · rename_i writes decoded
      have first := arithmetic_step op s writes live decoded
      obtain ⟨liveAfter, memory, pc, regs⟩ := ih _ first.live back
      refine ⟨liveAfter, memory.trans first.memory, ?_, ?_⟩
      · change (execute tail (step op s)).rip = _
        rw [pc, first.pc, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]
      · intro r member
        have untouched : r ∉ writes := by
          intro present
          have existsIn : writes.contains r = true := List.contains_iff_mem.mpr present
          have absent := List.all_eq_true.mp front r member
          rw [existsIn] at absent
          contradiction
        exact (regs r member).trans (first.regs r untouched)
    · contradiction

def arithmeticPath : List Instr := blockAdd ++ blockAdvance ++ blockMultiply ++ blockFold

set_option maxHeartbeats 5500000 in
theorem advanced_arithmetic (s : Cpu) (live : s.ms = none) (pad : Bool)
    (bit : (byteView s.mem).read64 (s.regs.get .rsp + 16#64) = BitVec.ofNat 64 pad.toNat)
    (r0 : (s.regs.get .r11).toNat < 2 ^ 60) (r1 : (s.regs.get .rbx).toNat < 2 ^ 60)
    (scale : (s.regs.get .rbp).toNat = (s.regs.get .rbx).toNat + (s.regs.get .rbx).toNat / 4)
    (bounded : accValue (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10) < 4 * radix ^ 2 + radix) :
    let m := byteView s.mem
    let p := s.regs.get .rsi
    let out := execute arithmeticPath s
    accValue (out.regs.get .r8) (out.regs.get .r9) (out.regs.get .r10) =
      foldedStep (s.regs.get .r11).toNat (s.regs.get .rbx).toNat (accValue (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10))
        (packWords (m.read64 p) (m.read64 (p + 8#64))) pad := by
  let added := execute blockAdd s
  let advanced := execute blockAdvance added
  let product := execute blockMultiply advanced
  let folded := execute blockFold product
  obtain ⟨a0, a1, a2, key0, key1, scaled, live1⟩ := block_add s live pad bit
  obtain ⟨_, _, live2, moved⟩ := advance_block added live1
  obtain ⟨c0, c1, c2, live3⟩ := block_multiply advanced live2
  obtain ⟨f0, f1, f2, _⟩ := block_fold product live3
  have keep (r : GPR) (count : r ≠ .rcx) (source : r ≠ .rsi) : advanced.regs.get r = added.regs.get r := by
    rw [moved, Regs.get_set_ne _ _ _ _ (Ne.symm count), Regs.get_set_ne _ _ _ _ (Ne.symm source)]
  simp only [arithmeticPath, execute_append]
  change accValue (folded.regs.get .r8) (folded.regs.get .r9) (folded.regs.get .r10) = _
  rw [f0, f1, f2, c0, c1, c2, keep .r8 (by decide) (by decide), keep .r9 (by decide) (by decide),
    keep .r10 (by decide) (by decide), keep .r11 (by decide) (by decide), keep .rbx (by decide) (by decide),
    keep .rbp (by decide) (by decide), a0, a1, a2, key0, key1, scaled]
  exact foldedStep_words _ _ _ _ _ _ _ _ pad r0 r1 scale bounded

end Crypto.Poly1305.X86_64
