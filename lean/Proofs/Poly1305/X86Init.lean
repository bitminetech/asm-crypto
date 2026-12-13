import Proofs.Poly1305.X86Code
import Proofs.Poly1305.State
import Proofs.ChaCha20.X86Finish
import Proofs.Keccak256.WordFrame

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg execute returnInstr)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (address_reconstruct write64_cells_outside)

def keyOperand (off : Val) : Operand := .mem (fromReg .rsi off)

def stateOperand (off : Val) : Operand := .mem (fromReg .rdi off)

def initKeyOperand (off : Val) : Operand := .mem (fromReg .rdi off)
def initStateOperand (off : Val) : Operand := .mem (fromReg .rsi off)

def initPrefix : List Instr :=
  [⟨.mov .q (.reg .rax) (initKeyOperand 0#64), 3⟩,
   ⟨.mov .q (.reg .rcx) (.imm lowMask), 10⟩,
   ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.mov .q (initStateOperand 24#64) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (initKeyOperand 8#64), 4⟩,
   ⟨.mov .q (.reg .rcx) (.imm highMask), 10⟩,
   ⟨.bin .and .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.mov .q (initStateOperand 32#64) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩,
   ⟨.shift .shr .q (.reg .rcx) (.imm8 2#8), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.mov .q (initStateOperand 40#64) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (initKeyOperand 16#64), 4⟩,
   ⟨.mov .q (initStateOperand 48#64) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (initKeyOperand 24#64), 4⟩,
   ⟨.mov .q (initStateOperand 56#64) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.imm 0#64), 7⟩,
   ⟨.mov .q (initStateOperand 0#64) (.reg .rax), 3⟩,
   ⟨.mov .q (initStateOperand 8#64) (.reg .rax), 4⟩,
   ⟨.mov .q (initStateOperand 16#64) (.reg .rax), 4⟩]

def initProgram : List Instr := initPrefix ++ [returnInstr]

theorem init_program_decoded : initInstructions.mapM decodeChunk = some initProgram := by
  decide +kernel

/-- The order of stores in the x86-64 initializer. -/
def storeOrder : List Nat := [3, 4, 5, 6, 7, 0, 1, 2]

def initStores (m : Arm64.Memory) (p : Word) (values : Nat → Word) :=
  storeOrder.foldl (fun before i => before.write64 (p + BitVec.ofNat 64 (8 * i)) (values i)) m

private theorem write64_cell (m : Arm64.Memory) (p v : Word) (i : Fin 8) :
    let a := p + BitVec.ofNat 64 i.val
    (m.write64 p v).cells a =
      some ((m.rawPerm a).map (fun perm => { perm with lazyFree := false }), v.extractLsb' (8 * i.val) 8) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;>
    simp (config := {decide := true}) [Arm64.Memory.write64, Arm64.Memory.write8, Arm64.Memory.rawPerm,
      BitVec.add_right_inj, Nat.reduceMul, BitVec.add_zero, Option.map]
  all_goals split <;> simp_all

private theorem write64_comm (m : Arm64.Memory) (p q v w : Word)
    (apart : ∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) :
    (m.write64 p v).write64 q w = (m.write64 q w).write64 p v := by
  apply Arm64.Memory.ext
  funext a
  by_cases close : (a - p).toNat < 8
  · let i : Fin 8 := ⟨(a - p).toNat, close⟩
    have atP : p + BitVec.ofNat 64 i.val = a := address_reconstruct _ _
    have far : 8 ≤ (a - q).toNat := by
      by_contra! near
      let j : Fin 8 := ⟨(a - q).toNat, near⟩
      exact apart i j (atP.trans (address_reconstruct q a).symm)
    rw [write64_cells_outside _ _ _ _ far, ← atP, write64_cell, write64_cell]
    rw [Arm64.Memory.rawPerm, Arm64.Memory.rawPerm, atP, write64_cells_outside _ _ _ _ far]
  · have far : 8 ≤ (a - p).toNat := Nat.le_of_not_gt close
    rw [write64_cells_outside _ _ _ _ far]
    by_cases near : (a - q).toNat < 8
    · let j : Fin 8 := ⟨(a - q).toNat, near⟩
      have atQ : q + BitVec.ofNat 64 j.val = a := address_reconstruct _ _
      rw [← atQ, write64_cell, write64_cell, Arm64.Memory.rawPerm, Arm64.Memory.rawPerm,
        atQ, write64_cells_outside _ _ _ _ far]
    · rw [write64_cells_outside _ _ _ _ (Nat.le_of_not_gt near),
        write64_cells_outside _ _ _ _ far, write64_cells_outside _ _ _ _ (Nat.le_of_not_gt near)]

theorem initStores_state (m : Arm64.Memory) (p : Word) (k : KeyWords) :
    initStores m p (initWord k) = initStateMemory m p k := by
  have order : storeOrder.Perm (List.range 8) := by decide +kernel
  unfold initStores
  rw [order.foldl_eq' (init := m)]
  · rfl
  · intro i hi j hj mem
    by_cases same : i = j
    · subst j
      rfl
    · apply write64_comm
      have iBound : i < 8 := List.mem_range.mp (order.subset hi)
      have jBound : j < 8 := List.mem_range.mp (order.subset hj)
      exact Crypto.Keccak256.wordAddress_ne (by omega) (by omega) same

theorem step_mov (s : Cpu) (dst src : Operand) (len : Nat)
    (live : s.ms = none) (safe : wellFormed2 dst src = true)
    (unlocked : (Op.mov .q dst src).lockIllegal = false) :
    step ⟨.mov .q dst src, len⟩ s =
      (s.writeOperand .q (s.rip + BitVec.ofNat 64 len) dst
        (s.readOperand .q (s.rip + BitVec.ofNat 64 len) src)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp only [step, Cpu.stopped, live, Option.isSome_none, safe, unlocked, Bool.not_true,
    Bool.false_eq_true, if_false]

theorem step_and (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .and .q (.reg dst) (.reg src), len⟩ s =
      let value := s.regs.get dst &&& s.regs.get src
      let (af, after) := s.undefBit
      ((after.setFlags (Flags.logic .q value af s.flags)).setReg .q dst value).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

theorem step_shr_two (s : Cpu) (r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.shift .shr .q (.reg r) (.imm8 2#8), len⟩ s =
      let before := s.regs.get r
      let value := before >>> (2 : Nat)
      let (cf, afterCF) := s.undefBit
      let (ofl, afterOF) := afterCF.undefBit
      let (af, afterAF) := afterOF.undefBit
      ((afterAF.setFlags (Flags.shiftFlags .shr .q before value 2 cf ofl af s.flags)).setReg .q r value).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Flags.shiftCount]

theorem step_add (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), len⟩ s =
      let a := s.regs.get dst
      let b := s.regs.get src
      ((s.setFlags (Flags.add .q a b s.flags)).setReg .q dst (a + b)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Flags.addResult,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

@[local simp] private theorem ms_setRip (s : Cpu) (p : Val) : (s.setRip p).ms = s.ms := rfl
@[local simp] private theorem ms_setReg (s : Cpu) (r : GPR) (v : Val) : (s.setReg .q r v).ms = s.ms := rfl
@[local simp] private theorem ms_setFlags (s : Cpu) (flags : Flags) : (s.setFlags flags).ms = s.ms := rfl
@[local simp] private theorem ms_undef (s : Cpu) : s.undefBit.2.ms = s.ms := rfl
@[local simp] private theorem ms_writeMem (s : Cpu) (p v : Val) : (s.writeMem .q p v).ms = s.ms := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem init_prefix_memory (s : Cpu) (live : s.ms = none)
    (apart : ∀ (i j : Nat) (a b : Fin 8), i < 4 → j < 8 →
      s.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val ≠
        s.regs.get .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b.val) :
    byteView (execute initPrefix s).mem =
      initStores (byteView s.mem) (s.regs.get .rsi) (initWord (readKeyWords (byteView s.mem) (s.regs.get .rdi))) := by
  have away (m : Arm64.Memory) (i j : Nat) (hi : i < 4) (hj : j < 8) (v : Val) :
      (m.write64 (BitVec.ofNat 64 (8 * j) + s.regs.get .rsi) v).read64
        (BitVec.ofNat 64 (8 * i) + s.regs.get .rdi) =
      m.read64 (BitVec.ofNat 64 (8 * i) + s.regs.get .rdi) := by
    apply Crypto.Keccak256.readWord_write_outside
    intro a b
    simpa only [BitVec.add_comm (BitVec.ofNat 64 (8 * i)), BitVec.add_comm (BitVec.ofNat 64 (8 * j))] using
      apart i j a b hi hj
  have noMask (w : Word) : w &&& 0xffffffffffffffff#64 = w := by bv_kernel
  have a13 (m : Arm64.Memory) (v : Val) := away m 1 3 (by decide) (by decide) v
  have a23 (m : Arm64.Memory) (v : Val) := away m 2 3 (by decide) (by decide) v
  have a24 (m : Arm64.Memory) (v : Val) := away m 2 4 (by decide) (by decide) v
  have a25 (m : Arm64.Memory) (v : Val) := away m 2 5 (by decide) (by decide) v
  have a33 (m : Arm64.Memory) (v : Val) := away m 3 3 (by decide) (by decide) v
  have a34 (m : Arm64.Memory) (v : Val) := away m 3 4 (by decide) (by decide) v
  have a35 (m : Arm64.Memory) (v : Val) := away m 3 5 (by decide) (by decide) v
  have a36 (m : Arm64.Memory) (v : Val) := away m 3 6 (by decide) (by decide) v
  simp only [Nat.reduceMul] at a13 a23 a24 a25 a33 a34 a35 a36
  simp (config := {decide := true}) [initPrefix, execute, step_mov, step_and, step_shr_two, step_add, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, fromReg, initStateOperand, initKeyOperand,
    Ea.addr, Ea.offset, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setFlags,
    Cpu.undefBit, Value.trunc, Value.writeView, noMask,
    X86.Size.mask, Regs.get_set_ne, Regs.get_set_same, initStores, storeOrder, initWord,
    readKeyWords, clampLow, clampHigh, byteView_write64, a13, a23, a24, a25, a33, a34, a35, a36,
    byteView_read64, BitVec.add_comm]

theorem init_memory (s : Cpu) (live : s.ms = none)
    (apart : ∀ (i j : Nat) (a b : Fin 8), i < 4 → j < 8 →
      s.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val ≠
        s.regs.get .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b.val) :
    byteView (execute initPrefix s).mem =
      initStateMemory (byteView s.mem) (s.regs.get .rsi) (readKeyWords (byteView s.mem) (s.regs.get .rdi)) := by
  rw [init_prefix_memory s live apart, initStores_state]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7200000 in
theorem init_prefix_registers (s : Cpu) (live : s.ms = none) :
    let out := execute initPrefix s
    out.rip = s.rip + 89#64 ∧ out.ms = none ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r) ∧
      out.xmm = s.xmm ∧ out.fsBase = s.fsBase ∧ out.gsBase = s.gsBase ∧ out.mmx = s.mmx ∧ out.mxcsr = s.mxcsr := by
  simp (config := {decide := true}) [initPrefix, execute, step_mov, step_and, step_shr_two, step_add,
    live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    fromReg, initStateOperand, initKeyOperand, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.reduceAdd]
  intro r notA notC
  simp [Regs.get_set_ne, Ne.symm notA, Ne.symm notC]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem init_prefix_status (s : Cpu) (live : s.ms = none) :
    (execute initPrefix s).regs.get .rax = 0#64 := by
  simp (config := {decide := true}) [initPrefix, execute, step_mov, step_and, step_shr_two, step_add,
    live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    fromReg, initStateOperand, initKeyOperand, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.reduceAdd]

structure InitEntry (s : Cpu) : Prop where
  running : s.ms = none
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  separateKey : ∀ (i j : Nat) (a b : Fin 8), i < 4 → j < 8 →
    s.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val ≠
      s.regs.get .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b.val
  separateReturn : ∀ i : Fin 8, 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rsi).toNat

attribute [local irreducible] initPrefix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5400000 in
theorem init_serial (s : Cpu) (entry : InitEntry s) :
    let out := execute initProgram s
    byteView out.mem = initStateMemory (byteView s.mem) (s.regs.get .rsi)
      (readKeyWords (byteView s.mem) (s.regs.get .rdi)) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.ms = none ∧
    ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rsp → out.regs.get r = s.regs.get r := by
  let body := execute initPrefix s
  obtain ⟨_, live, preserved, _⟩ := init_prefix_registers s entry.running
  change body.ms = none at live
  have stack : body.regs.get .rsp = s.regs.get .rsp := preserved _ (by decide) (by decide)
  have memory := init_memory s entry.running entry.separateKey
  have retWord : body.mem.readSize .q (body.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    exact initStateMemory_frame _ _ _ _ (entry.separateReturn i)
  have target : canonical (body.mem.readSize .q (body.regs.get .rsp)) = true := retWord ▸ entry.returnCanonical
  have effect := Crypto.ChaCha20.X86_64.return_effect body (by simp [Cpu.stopped, live]) target
  have finish : execute initProgram s = step returnInstr body := by
    simp only [initProgram, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, body]
  dsimp only
  rw [finish, effect]
  refine ⟨memory, retWord, ?_, live, ?_⟩
  · simp [Regs.get_set_same, stack]
  · intro r notA notC notSP
    simpa [Regs.get_set_ne, Ne.symm notSP] using preserved r notA notC

end Crypto.Poly1305.X86_64
