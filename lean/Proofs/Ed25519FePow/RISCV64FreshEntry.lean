import Proofs.Ed25519FePow.RISCV64FreshRound
import Proofs.RISCV64.Generated.SailEd25519FePowEntryDecode
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg Instruction)
open Crypto.Poly1305.RISCV64
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add (Words)
open EthLib.Base.ByteOrder (toLE)

def saved (s : CPU) := execute (callerEnter 96) s
def arguments : List Op := [scalar (.add 8 0 12) 2, scalar (.add 18 0 11) 2]
def copyStart (s : CPU) := execute arguments (saved s)
def copied (s : CPU) := execute (inputCopy.code 4) (copyStart s)
def seed : List Op :=
  [scalar (.addi 5 0 1#64) 2, scalar (.store .double 5 2 32#64) 2,
    scalar (.store .double 0 2 40#64) 2, scalar (.store .double 0 2 48#64) 2,
    scalar (.store .double 0 2 56#64) 2, scalar (.addi 9 0 254#64) 4]
def entered (s : CPU) := execute powerSetup s
def seedWord (i : Nat) : Addr := if i = 0 then 1#64 else 0#64

theorem entry_shape :
    powerSetup = callerEnter 96 ++ arguments ++ inputCopy.code 4 ++ seed := by decide +kernel

theorem entered_split (s : CPU) : entered s = execute seed (copied s) := by
  rw [entered, entry_shape, execute_append, execute_append, execute_append]
  rfl

structure SetupFacts (s : CPU) : Prop where
  stack : (copyStart s).reg 2#5 = localStack s
  src : (copyStart s).reg 10#5 = s.reg 10#5
  dst : (copyStart s).reg 8#5 = s.reg 12#5
  table : (copyStart s).reg 18#5 = s.reg 11#5
  pc : (copyStart s).pc = s.pc + 32#64
  mem : (copyStart s).mem = (saved s).mem

private theorem argument_regs (s : CPU) :
    (execute arguments s).regs = ((s.put 8#5 (s.reg 12#5)).put 18#5 (s.reg 11#5)).regs := by
  simp [arguments, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, CPU.advance, CPU.reg, CPU.put]

private theorem saved_reg (s : CPU) (r : Reg) : (saved s).reg r = (s.put 2#5 (localStack s)).reg r := by
  unfold saved CPU.reg
  rw [(caller_enter_execution s 96).1]
  rfl

attribute [local irreducible] saved copyStart

theorem setup_facts (s : CPU) : SetupFacts s := by
  have h := caller_enter_execution s 96
  have old := saved_reg s
  have moved : (copyStart s).regs = (((saved s).put 8#5 ((saved s).reg 12#5)).put 18#5 ((saved s).reg 11#5)).regs := by
    rw [copyStart]
    exact argument_regs (saved s)
  have regs (r : Reg) : (copyStart s).reg r = (((saved s).put 8#5 ((saved s).reg 12#5)).put 18#5 ((saved s).reg 11#5)).reg r :=
    congrArg (fun regs => ({s with regs} : CPU).reg r) moved
  have sameMem : (copyStart s).mem = (saved s).mem := by rw [copyStart]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, sameMem⟩
  · rw [regs]
    simp [Crypto.RISCV64.reg_put, old 2#5]
  · rw [regs]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, show (10#5 : Reg) ≠ 18#5 by decide, show (10#5 : Reg) ≠ 8#5 by decide,
      show (10#5 : Reg) ≠ 0#5 by decide, if_neg, old 10#5, show (10#5 : Reg) ≠ 2#5 by decide]
  · rw [regs]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, show (8#5 : Reg) ≠ 18#5 by decide, if_neg, if_pos, old 12#5,
      show (12#5 : Reg) ≠ 2#5 by decide, show (12#5 : Reg) ≠ 0#5 by decide]
  · rw [regs]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_pos, old 11#5, show (11#5 : Reg) ≠ 2#5 by decide,
      show (11#5 : Reg) ≠ 0#5 by decide, if_neg]
  · rw [copyStart]
    change (saved s).pc + 2#64 + 2#64 = _
    have pc : (saved s).pc = s.pc + 28#64 := by rw [saved]; exact h.2.1
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

attribute [local semireducible] saved copyStart

structure SeedFacts (s : CPU) : Prop where
  pc : (execute seed s).pc = s.pc + 14#64
  counter : (execute seed s).reg 9#5 = 254#64
  memory : (execute seed s).mem = writeWords s.mem (s.reg 2#5 + 32#64) seedWord 4
  keeps : ∀ r, r ≠ 5#5 → r ≠ 9#5 → (execute seed s).reg r = s.reg r

theorem seed_facts (s : CPU) : SeedFacts s := by
  have simple (m : Arm64.Memory) (x : Addr) :
      (((m.write64 (x + 32#64) 1#64).write64 (x + 40#64) 0#64).write64
        (x + 48#64) 0#64).write64 (x + 56#64) 0#64 = writeWords m (x + 32#64) seedWord 4 := by
    simp only [writeWords, seedWord, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s.pc + 2#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl
  · simp [seed, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]
  · simpa (config := {decide := true}) [seed, execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.store, CPU.reg, CPU.put,
      CPU.advance, CPU.write] using simple s.mem (s.reg 2#5)
  · intro r a b
    have test : ∀ x : Reg, x ≠ 5#5 → x ≠ 9#5 → seed.all (fun op => decide (op.target ≠ some x)) = true :=
      by decide +kernel
    exact execute_keeps_register _ _ _ (test r a b)

theorem seed_data (s : CPU) :
    dataEvents seed s = [.write (s.reg 2#5 + 32#64) .double, .write (s.reg 2#5 + 40#64) .double,
      .write (s.reg 2#5 + 48#64) .double, .write (s.reg 2#5 + 56#64) .double] := by
  simp (config := {decide := true}) [seed, dataEvents, scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.reg_write]

theorem seed_one (s : CPU) : accumulator (execute seed s) = toLE 32 1 := by
  have effect := seed_facts s
  have sp := effect.keeps 2#5 (by decide) (by decide)
  have word (i : Fin 4) :
      (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + BitVec.ofNat 64 (8 * i.val)) = seedWord i.val := by
    rw [effect.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  unfold accumulator fieldAt memoryWords
  rw [sp]
  have zero := word 0
  change (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 0#64) = _ at zero
  rw [BitVec.add_zero] at zero
  have w1 := word 1
  have w2 := word 2
  have w3 := word 3
  change (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 8#64) = 0#64 at w1
  change (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 16#64) = 0#64 at w2
  change (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 24#64) = 0#64 at w3
  have words :
      (⟨(execute seed s).mem.read64 (s.reg 2#5 + 32#64),
        (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 8#64),
        (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 16#64),
        (execute seed s).mem.read64 (s.reg 2#5 + 32#64 + 24#64)⟩ : Words) =
      ⟨seedWord 0, 0, 0, 0⟩ := by rw [zero, w1, w2, w3]; rfl
  exact (congrArg Words.bytes words).trans (by decide +kernel)

theorem setup_registers (s : CPU) :
    (entered s).reg 2#5 = localStack s ∧ (entered s).reg 8#5 = s.reg 12#5 ∧
      (entered s).reg 18#5 = s.reg 11#5 := by
  have a := setup_facts s
  have keeps (r : Reg) (notTmp : r ≠ 5#5) (notLoop : r ≠ 9#5) :
      (entered s).reg r = (copyStart s).reg r := by
    rw [entered_split]
    exact ((seed_facts (copied s)).keeps r notTmp notLoop).trans
      (execute_keeps_register _ _ _ (by
        have test : ∀ x : Reg, x ≠ 5#5 → (inputCopy.code 4).all (fun op => decide (op.target ≠ some x)) = true :=
          by decide +kernel
        exact test r notTmp))
  exact ⟨(keeps _ (by decide) (by decide)).trans a.stack, (keeps _ (by decide) (by decide)).trans a.dst,
    (keeps _ (by decide) (by decide)).trans a.table⟩

theorem setup_control (s : CPU) : (entered s).pc = s.pc + 70#64 ∧ (entered s).reg 9#5 = 254#64 := by
  rw [entered_split]
  have start := setup_facts s
  have copyPC : (copied s).pc = (copyStart s).pc + 24#64 := by
    simp [copied, inputCopy, CopySpec.code, CopySpec.pair, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.put, CPU.write, BitVec.add_assoc]
  refine ⟨?_, (seed_facts (copied s)).counter⟩
  rw [(seed_facts (copied s)).pc, copyPC, start.pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem input_region_byte {base : Addr} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (inputRegion c.cpu).Contains (c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (inputRegion c.cpu) c.inputRAM.noWrap _
    (by have := i.isLt; have := j.isLt; change 8 * i.val + j.val < 32; omega)

theorem entry_copy_value {base : Addr} (c : Invocation base) :
    CopyEffect inputCopy (copyStart c.cpu) (copied c.cpu) 4 := by
  apply copy_value _ _ (by decide) (by decide)
  intro i j
  have setup := setup_facts c.cpu
  change 32 ≤ ((copyStart c.cpu).reg 10#5 + 0#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
    ((copyStart c.cpu).reg 2#5 + 0#64)).toNat
  rw [BitVec.add_zero, BitVec.add_zero, setup.src, setup.stack, localStack_from_bottom]
  exact stack_slice_outside c (fun h => c.stackInput _ ⟨h, input_region_byte c i j⟩) 64 32 (by decide) (by decide)

theorem entry_cells {base : Addr} (c : Invocation base) (p : Addr)
    (outsideSnapshot : 32 ≤ (p - localStack c.cpu).toNat)
    (outsideSeed : 32 ≤ (p - (localStack c.cpu + 32#64)).toNat) :
    (entered c.cpu).mem.cells p = (saved c.cpu).mem.cells p := by
  have copy := entry_copy_value c
  have start := setup_facts c.cpu
  have sp : (copied c.cpu).reg 2#5 = localStack c.cpu := (copy.preserved _ (by decide)).trans start.stack
  rw [entered_split, (seed_facts (copied c.cpu)).memory, sp]
  refine (writeWords_outside _ _ _ _ _ outsideSeed).trans ?_
  rw [copy.memory]
  have addr : inputCopy.target (copyStart c.cpu) = localStack c.cpu := by
    change (copyStart c.cpu).reg 2#5 + 0#64 = _
    rw [BitVec.add_zero, start.stack]
  rw [addr]
  exact (writeWords_outside _ _ _ _ _ outsideSnapshot).trans (congrArg (fun m => m.cells p) start.mem)

theorem frame_area {base : Addr} (c : Invocation base) : ByteArea c.cpu (localStack c.cpu) 208 := by
  rw [localStack_from_bottom]
  exact c.stack.slice 64 208 (by decide) (by decide) (by decide)

theorem saved_slot_lt (slot : FrameSlot) (used : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot used)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem setup_grants {base : Addr} (c : Invocation base)
    (a : Access) (member : a ∈ dataEvents powerSetup c.cpu) :
    a.permitted c.cpu.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have none (s : CPU) : dataEvents arguments s = [] := rfl
  rw [entry_shape, dataEvents_append, dataEvents_append, dataEvents_append, none] at member
  simp only [List.mem_append, List.not_mem_nil, or_false, execute_append] at member
  rcases member with (save | snap) | init
  · rw [caller_enter_data] at save
    obtain ⟨slot, used, rfl⟩ := List.mem_map.mp save
    have bound := saved_slot_lt slot used
    exact (frame_area c).writeWord (96 + 8 * slot.index) (by omega) (by omega)
  · have seen : a ∈ dataEvents (inputCopy.code 4) (copyStart c.cpu) := snap
    obtain ⟨i, fit, rd | wr⟩ := copy_data inputCopy _ (by decide) (by decide) 4 a seen
    · rw [rd]
      have addr : inputCopy.source (copyStart c.cpu) = c.cpu.reg 10#5 := by
        change (copyStart c.cpu).reg 10#5 + 0#64 = _
        rw [BitVec.add_zero, (setup_facts c.cpu).src]
      rw [addr]
      have word := c.inputWords ⟨i, fit⟩
      refine ⟨?_, word.ram⟩
      change (((c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i)).toNat % 8 == 0) &&
        c.cpu.mem.canRead (c.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8) = true
      rw [word.aligned, word.read]
      rfl
    · rw [wr]
      have addr : inputCopy.target (copyStart c.cpu) = localStack c.cpu := by
        change (copyStart c.cpu).reg 2#5 + 0#64 = _
        rw [BitVec.add_zero, (setup_facts c.cpu).stack]
      rw [addr]
      exact (frame_area c).writeWord (8 * i) (by omega) (by omega)
  · have seen : a ∈ dataEvents seed (copied c.cpu) := init
    have sp := (entry_copy_value c).preserved 2#5 (by decide)
    rw [(setup_facts c.cpu).stack] at sp
    rw [seed_data, sp] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    · exact (frame_area c).writeWord 32 (by decide) (by decide)
    · exact (frame_area c).writeWord 40 (by decide) (by decide)
    · exact (frame_area c).writeWord 48 (by decide) (by decide)
    · exact (frame_area c).writeWord 56 (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem entry_trace {base : Addr} (c : Invocation base) :
    BorrowedSailTrace (scope base c.cpu).protected c.cpu (observePolyCode powerSetup c.cpu) (entered c.cpu) := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.entry
  apply trace_from_window 0 30 powerSetup c.text c.even pc
    (by decide +kernel) (by unfold Crypto.RISCV64.SailPort.ChunkPacked; decide +kernel)
    (setup_grants c) (by decide +kernel) (by decide +kernel) ?_ c.permissions
  intro m j profile fit
  apply Crypto.RISCV64.SailPort.ed25519fepowentryDecodeAtStarts m profile j
  rw [← Option.some.inj Crypto.RISCV64.SailPort.ed25519fepowentryDecodeStartsComplete]
  exact List.mem_range.mpr fit

theorem entry_start {base : Addr} (c : Invocation base) : RoundStart c 254 (entered c.cpu) := by
  have run := entry_trace c
  obtain ⟨sp, dst, table⟩ := setup_registers c.cpu
  obtain ⟨pc, count⟩ := setup_control c.cpu
  refine ⟨pc.trans (congrArg (· + 70#64) c.entry), count,
    ⟨sp, dst, table, c.text.native run, c.multiplier.native run, area_after run c.stack,
      c.permissions.preserved run.permissions, ?_, ?_⟩⟩
  · intro j
    have word := c.exponentWords j
    exact ⟨word.ram, word.aligned, run.keepsRead _ _ word.read⟩
  · intro j
    refine (read64_eq_of_cells (n := c.cpu.mem) _ (fun k => ?_)).trans ?_
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have there := caller_region_contains_offset (exponentRegion c.cpu) c.exponentRAM.noWrap (8 * j.val + k.val)
        (by have := j.isLt; have := k.isLt; change 8 * j.val + k.val < 32; omega)
      exact readonly_cell run c.permissions _ (fun h =>
        h.elim (fun stack => c.stackExponent _ ⟨stack, there⟩) (fun dst => c.outputExponent _ ⟨dst, there⟩))
    · rw [exponentValue, fieldAt, exponent_word_eq]
      generalize hj : j = i
      fin_cases i <;> simp [exponentLimb, memoryWords, BitVec.add_zero] <;> rfl

theorem entry_one (s : CPU) : accumulator (entered s) = toLE 32 1 := by
  rw [entered_split]
  exact seed_one (copied s)

theorem saved_address (s : CPU) : savedBase s = localStack s + 96#64 := by
  unfold savedBase localStack
  bv_omega

theorem entry_original {base : Addr} (c : Invocation base) :
    initialValue (entered c.cpu) = fieldAt c.cpu (c.cpu.reg 10#5) := by
  have frame := setup_facts c.cpu
  have copy := entry_copy_value c
  have source : inputCopy.source (copyStart c.cpu) = c.cpu.reg 10#5 := by
    change (copyStart c.cpu).reg 10#5 + 0#64 = _
    rw [BitVec.add_zero, frame.src]
  have target : inputCopy.target (copyStart c.cpu) = localStack c.cpu := by
    change (copyStart c.cpu).reg 2#5 + 0#64 = _
    rw [BitVec.add_zero, frame.stack]
  have sp : (copied c.cpu).reg 2#5 = localStack c.cpu := (copy.preserved _ (by decide)).trans frame.stack
  have snap := words_copied copy
  rw [source, target] at snap
  unfold initialValue
  rw [(setup_registers c.cpu).1]
  refine (field_eq_cells _ (copied c.cpu) _ (fun j => ?_)).trans (snap.trans (field_eq_cells _ _ _ (fun j => ?_)))
  · rw [entered_split, (seed_facts (copied c.cpu)).memory, sp]
    apply writeWords_outside
    rw [bv_add_sub_add_left]
    exact (show ∀ j : Fin 32, 32 ≤ (BitVec.ofNat 64 j.val - 32#64).toNat by decide +kernel) j
  · rw [frame.mem, saved, (caller_enter_execution c.cpu 96).2.2, saved_address, stack_slot_offset c.cpu 96 104 (by decide)]
    apply writeWords_outside
    exact stack_slice_outside c (fun h => c.stackInput _ ⟨h, caller_region_contains_offset
      (inputRegion c.cpu) c.inputRAM.noWrap j.val j.isLt⟩) 160 104 (by decide) (by decide)

theorem saved_cells_outside (s t : CPU) (stack : t.reg 2#5 = localStack s) (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    32 ≤ (p - localStack s).toNat ∧ RoundPreserved t p := by
  rw [saved_address]
  have v (k : Addr) : localStack s + 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (localStack s + k) = 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - k := by
    bv_omega
  have zero := v 0#64
  rw [BitVec.add_zero] at zero
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · rw [zero]
    exact (show ∀ (i : Fin 13) (j : Fin 8), 32 ≤ (96#64 + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val - 0#64).toNat by decide +kernel) i j
  · rw [stack, show localStack s - 64#64 = localStack s + (-64#64) by bv_omega, v (-64#64)]
    exact (show ∀ (i : Fin 13) (j : Fin 8), 64 ≤ (96#64 + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val - (-64#64)).toNat by decide +kernel) i j
  · rw [stack, v 32#64]
    exact (show ∀ (i : Fin 13) (j : Fin 8), 32 ≤ (96#64 + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val - 32#64).toNat by decide +kernel) i j
  · rw [stack, v 64#64]
    exact (show ∀ (i : Fin 13) (j : Fin 8), 32 ≤ (96#64 + BitVec.ofNat 64 (8 * i.val) +
      BitVec.ofNat 64 j.val - 64#64).toNat by decide +kernel) i j

theorem entry_saved {base : Addr} (c : Invocation base) (i : Fin 13) :
    (entered c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  refine (read64_eq_of_cells _ (fun j => ?_)).trans (caller_enter_saved c.cpu 96 i)
  have stack := (setup_registers c.cpu).1
  have outside := saved_cells_outside c.cpu (entered c.cpu) stack i j
  have seedOutside := outside.2.acc
  rw [stack] at seedOutside
  exact entry_cells c _ outside.1 seedOutside

end Crypto.Ed25519.FePow.RISCV64
