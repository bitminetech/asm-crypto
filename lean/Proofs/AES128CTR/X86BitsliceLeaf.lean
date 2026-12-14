import Proofs.AES128CTR.X86BitsliceCore
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers popInstruction restoreSlot pop_step store64_outside)
open Crypto.X86_64 (read64_write64 stack_read_other)
open Crypto.ARM64.Imported (region_store_delta)

def leafSaveSlots : List (GPR × Nat) := [(.r12, 2), (.r13, 2), (.r14, 2), (.r15, 2)]
def leafEnterCode : List Instr := leafSaveSlots.map fun (r, n) => ⟨.push .q (.reg r), n⟩
def leafLeaveCode : List Instr := leafSaveSlots.reverse.map popInstruction ++ [⟨.ret, 1⟩]

theorem leaf_frame_bound :
    (bitsliceInstructions.take 4).mapM decodeChunk = some leafEnterCode ∧
    (bitsliceInstructions.drop 362).mapM decodeChunk = some leafLeaveCode := by
  decide +kernel

def leafStack (s : Cpu) : Val := s.regs.get .rsp - 32#64

def leafSavedWord (s : Cpu) (i : Fin 5) : Val :=
  (#v[s.regs.get .r15, s.regs.get .r14, s.regs.get .r13, s.regs.get .r12,
    s.mem.readSize .q (s.regs.get .rsp)]).get i

private def leafWriteAddress (s : Cpu) (i : Fin 5) : Val := leafStack s + BitVec.ofNat 64 (8 * i.val)

private def leafWrites (s : Cpu) (m : Mem) (indices : List (Fin 5)) : Mem :=
  indices.foldl (fun mem i => mem.writeSize .q (leafWriteAddress s i) (leafSavedWord s i)) m

def leafSaveMemory (s : Cpu) : Mem :=
  leafWrites s s.mem [3, 2, 1, 0]

theorem bitslice_leaf_enter (s : Cpu) (live : s.ms = none) :
    execute leafEnterCode s = {s with regs := s.regs.set .rsp (leafStack s), mem := leafSaveMemory s, rip := s.rip + 8#64} := by
  change X86.run leafEnterCode s = _
  rw [leafEnterCode, run_save_registers _ _ live]
  simp (config := {decide := true}) [leafSaveSlots, saveRegister, leafSaveMemory, leafStack, leafWrites,
    leafWriteAddress, leafSavedWord, Vector.get,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem lane_stores_outside (m : Mem) (base : Val) (words : Words) (indices : List (Fin 8)) (p : Val)
    (outside : 64 ≤ (p - base).toNat) : (writeLanes m base words indices).read p = m.read p := by
  induction indices generalizing m with
  | nil => rfl
  | cons i tail ih =>
    have apart : 8 ≤ (p - laneAddress base i).toNat :=
      region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
    exact (ih _).trans (store64_outside _ _ _ _ apart)

theorem lane_stores_word_outside (m : Mem) (base : Val) (words : Words) (p : Val)
    (outside : ∀ j : Fin 8, 64 ≤ ((p + BitVec.ofNat 64 j.val) - base).toNat) :
    (writeLanes m base words (List.finRange 8)).readSize .q p = m.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  intro j fits
  exact lane_stores_outside _ _ _ _ _ (outside ⟨j, fits⟩)

def leafAtReturn (s : Cpu) : Cpu := leafSaveSlots.reverse.foldl restoreSlot s

private theorem pop_sequence (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none) :
    execute (slots.map popInstruction) s = slots.foldl restoreSlot s := by
  induction slots generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [execute, List.map_cons, List.foldl_cons, pop_step _ _ live]
    exact ih _ live

private theorem leaf_pop_effect (s : Cpu) (live : s.ms = none) :
    execute (leafSaveSlots.reverse.map popInstruction) s = leafAtReturn s := pop_sequence s _ live

private theorem leaf_pop_values (s : Cpu) :
    let ready := leafAtReturn s
    ready.regs.get .rsp = s.regs.get .rsp + 32#64 ∧
    ready.regs.get .r15 = s.mem.readSize .q (s.regs.get .rsp) ∧
    ready.regs.get .r14 = s.mem.readSize .q (s.regs.get .rsp + 8#64) ∧
    ready.regs.get .r13 = s.mem.readSize .q (s.regs.get .rsp + 16#64) ∧
    ready.regs.get .r12 = s.mem.readSize .q (s.regs.get .rsp + 24#64) := by
  simp (config := {decide := true}) only [leafAtReturn, leafSaveSlots, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, restoreSlot, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.reduceAdd, and_self]

theorem leaf_ret_values (s : Cpu) (live : s.ms = none) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := step ⟨.ret, 1⟩ s
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (∀ r, r ≠ .rsp → out.regs.get r = s.regs.get r) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.mem = s.mem ∧ out.ms = none := by
  dsimp only
  rw [step_ret_taken live (show canonical (s.readMem .q (s.regs.get .rsp)) = true from target)]
  refine ⟨?_, ?_, rfl, rfl, live⟩
  · change (s.regs.set .rsp (Value.writeView .q (s.regs.get .rsp) (s.regs.get .rsp + 8#64))).get .rsp = _
    rw [Regs.get_set_same, Value.writeView_q]
  · intro r other
    change (s.regs.set .rsp (Value.writeView .q (s.regs.get .rsp) (s.regs.get .rsp + 8#64))).get r = _
    exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

private theorem pop_frame (s : Cpu) (slots : List (GPR × Nat)) :
    (slots.foldl restoreSlot s).mem = s.mem ∧ (slots.foldl restoreSlot s).ms = s.ms := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i tail ih =>
    obtain ⟨mem, status⟩ := ih (restoreSlot s i)
    exact ⟨mem, status⟩

private theorem leaf_pop_frame (s : Cpu) :
    (leafAtReturn s).mem = s.mem ∧ (leafAtReturn s).ms = s.ms := pop_frame s _

private theorem leaf_pop_keeps_reg (s : Cpu) (r : GPR) (keep : r = .rbx ∨ r = .rbp) :
    (leafAtReturn s).regs.get r = s.regs.get r := by
  rcases keep with rfl | rfl <;>
    simp (config := {decide := true}) only [leafAtReturn, leafSaveSlots, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, restoreSlot, Regs.get_set_ne]

attribute [local irreducible] leafAtReturn

private theorem leaf_leave_code (s : Cpu) (live : s.ms = none) :
    execute leafLeaveCode s = step ⟨.ret, 1⟩ (leafAtReturn s) := by
  unfold leafLeaveCode
  rw [show execute (leafSaveSlots.reverse.map popInstruction ++ [⟨.ret, 1⟩]) s =
    step ⟨.ret, 1⟩ (execute (leafSaveSlots.reverse.map popInstruction) s) by
      simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]]
  rw [leaf_pop_effect _ live]

theorem leaf_leave_keeps_reg (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 32#64)) = true)
    (r : GPR) (keep : r = .rbx ∨ r = .rbp) : (execute leafLeaveCode s).regs.get r = s.regs.get r := by
  have neq : r ≠ .rsp := by rcases keep with rfl | rfl <;> decide
  rw [leaf_leave_code s live]
  obtain ⟨copy, status⟩ := leaf_pop_frame s
  have address := (leaf_pop_values s).1
  have safe : canonical ((leafAtReturn s).mem.readSize .q ((leafAtReturn s).regs.get .rsp)) = true := by
    rwa [copy, address]
  exact ((leaf_ret_values (leafAtReturn s) (status.trans live) safe).2.1 r neq).trans
    (leaf_pop_keeps_reg s r keep)

theorem leaf_leave_keeps_rax (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 32#64)) = true) :
    (execute leafLeaveCode s).regs.get .rax = s.regs.get .rax := by
  have preserved : (leafAtReturn s).regs.get .rax = s.regs.get .rax := by
    simp (config := {decide := true}) only [leafAtReturn, leafSaveSlots, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, restoreSlot, Regs.get_set_ne]
  rw [leaf_leave_code s live]
  obtain ⟨copy, status⟩ := leaf_pop_frame s
  have address := (leaf_pop_values s).1
  have safe : canonical ((leafAtReturn s).mem.readSize .q ((leafAtReturn s).regs.get .rsp)) = true := by
    rwa [copy, address]
  exact ((leaf_ret_values (leafAtReturn s) (status.trans live) safe).2.1 .rax (by decide)).trans preserved

set_option maxHeartbeats 400000 in
theorem leaf_leave_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 32#64)) = true) :
    let out := execute leafLeaveCode s
    out.regs.get .rsp = s.regs.get .rsp + 40#64 ∧
    out.regs.get .r15 = s.mem.readSize .q (s.regs.get .rsp) ∧
    out.regs.get .r14 = s.mem.readSize .q (s.regs.get .rsp + 8#64) ∧
    out.regs.get .r13 = s.mem.readSize .q (s.regs.get .rsp + 16#64) ∧
    out.regs.get .r12 = s.mem.readSize .q (s.regs.get .rsp + 24#64) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp + 32#64) ∧ out.mem = s.mem ∧ out.ms = none := by
  let ready := leafAtReturn s
  have code : execute leafLeaveCode s = step ⟨.ret, 1⟩ ready := leaf_leave_code s live
  obtain ⟨sp, r15, r14, r13, r12⟩ := leaf_pop_values s
  obtain ⟨memory, alive⟩ := leaf_pop_frame s
  have running : ready.ms = none := alive.trans live
  have proof : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [memory, sp]
    exact target
  obtain ⟨outSP, preserved, rip, mem, status⟩ := leaf_ret_values ready running proof
  dsimp only
  rw [code]
  refine ⟨?_, (preserved _ (by decide)).trans r15, (preserved _ (by decide)).trans r14,
    (preserved _ (by decide)).trans r13, (preserved _ (by decide)).trans r12,
    ?_, mem.trans memory, status⟩
  · rw [outSP, sp, BitVec.add_assoc]
    rfl
  · rw [rip, memory, sp]

structure BitsliceLeafSeparation (s : Cpu) : Prop where
  lanesOutsideFrame : ∀ (i j : Fin 8), 32 ≤
    ((laneAddress (s.regs.get .rdi) i + BitVec.ofNat 64 j.val) - leafStack s).toNat
  directionOutsideFrame : ∀ j : Fin 8, 32 ≤
    ((s.regs.get .rsi + BitVec.ofNat 64 j.val) - leafStack s).toNat
  frameOutsideLanes : ∀ (i : Fin 5) (j : Fin 8), 64 ≤
    ((leafStack s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - s.regs.get .rdi).toNat
  literalsOutsideFrame : ∀ p ∈
    ((List.finRange 3).map bitMaskOffset ++ (List.finRange 12).map byteMaskOffset),
    ∀ j : Fin 8, 32 ≤
      ((s.rip - BitVec.ofNat 64 bitsliceOffset + BitVec.ofNat 64 p + BitVec.ofNat 64 j.val) - leafStack s).toNat

theorem leaf_memory_outside (s : Cpu) (p : Val) (outside : 32 ≤ (p - leafStack s).toNat) :
    (leafSaveMemory s).read p = s.mem.read p := by
  have apart (d : Nat) (bound : d + 8 ≤ 32) :
      8 ≤ (p - (leafStack s + BitVec.ofNat 64 d)).toNat :=
    region_store_delta _ _ _ _ _ bound outside
  change ((s.mem.writeSize .q (leafStack s + 24#64) (s.regs.get .r12)
      |>.writeSize .q (leafStack s + 16#64) (s.regs.get .r13)
      |>.writeSize .q (leafStack s + 8#64) (s.regs.get .r14))
      |>.writeSize .q (leafStack s + 0#64) (s.regs.get .r15)).read p = _
  rw [store64_outside _ _ _ _ (apart 0 (by decide)),
    store64_outside _ _ _ _ (apart 8 (by decide)),
    store64_outside _ _ _ _ (apart 16 (by decide)),
    store64_outside _ _ _ _ (apart 24 (by decide))]

theorem leaf_memory_word_outside (s : Cpu) (p : Val)
    (apart : ∀ j : Fin 8, 32 ≤ ((p + BitVec.ofNat 64 j.val) - leafStack s).toNat) :
    (leafSaveMemory s).readSize .q p = s.mem.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  intro j fits
  exact leaf_memory_outside s _ (apart ⟨j, fits⟩)

private theorem leaf_word_other (s : Cpu) (m : Mem) (i j : Fin 5) (diff : i ≠ j) :
    (m.writeSize .q (leafWriteAddress s j) (leafSavedWord s j)).readSize .q (leafWriteAddress s i) =
      m.readSize .q (leafWriteAddress s i) := by
  unfold leafWriteAddress
  apply stack_read_other
  have apart : ∀ (i j : Fin 5) (b : Fin 8), i ≠ j →
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 b.val - BitVec.ofNat 64 (8 * j.val)).toNat := by
    decide +kernel
  exact fun b => apart i j b diff

private theorem leaf_word_writes (s : Cpu) (m : Mem) (i : Fin 5) (writes : List (Fin 5)) :
    (leafWrites s m writes).readSize .q (leafWriteAddress s i) =
      if i ∈ writes then leafSavedWord s i else m.readSize .q (leafWriteAddress s i) := by
  induction writes generalizing m with
  | nil => simp [leafWrites]
  | cons j tail ih =>
    change (leafWrites s (m.writeSize .q (leafWriteAddress s j) (leafSavedWord s j)) tail).readSize .q
      (leafWriteAddress s i) = _
    rw [ih]
    by_cases rest : i ∈ tail
    · simp [rest]
    · by_cases same : i = j
      · subst j
        simp [rest, read64_write64]
      · simp [rest, same, leaf_word_other s m i j same]

theorem leaf_saved_word (s : Cpu) (i : Fin 5) :
    (leafSaveMemory s).readSize .q (leafStack s + BitVec.ofNat 64 (8 * i.val)) = leafSavedWord s i := by
  change (leafWrites s s.mem [3, 2, 1, 0]).readSize .q (leafWriteAddress s i) = _
  rw [leaf_word_writes]
  by_cases isLink : i = 4
  · subst i
    rw [if_neg (by decide)]
    change s.mem.readSize .q (leafStack s + 32#64) = s.mem.readSize .q (s.regs.get .rsp)
    rw [leafStack, BitVec.sub_add_cancel]
  · have here : ∀ i : Fin 5, i ≠ 4 → i ∈ ([3, 2, 1, 0] : List (Fin 5)) := by decide +kernel
    rw [if_pos (here _ isLink)]

def executeBitslice (s : Cpu) : Cpu := execute leafLeaveCode (executeBitsliceCore (execute leafEnterCode s))

attribute [local irreducible] executeBitsliceCore execute Mem.readSize leafSaveMemory

theorem bitslice_entered_literals (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 bitsliceOffset) (literals : BitsliceLiterals base s.mem)
    (apart : BitsliceLeafSeparation s) : BitsliceLiterals base (execute leafEnterCode s).mem := by
  have origin : s.rip - BitVec.ofNat 64 bitsliceOffset = base := by rw [pc, BitVec.add_sub_cancel]
  have memory := congrArg Cpu.mem (bitslice_leaf_enter s live)
  have mask (p : Nat) (present : p ∈ ((List.finRange 3).map bitMaskOffset ++ (List.finRange 12).map byteMaskOffset)) :
      (execute leafEnterCode s).mem.readSize .q (base + BitVec.ofNat 64 p) = s.mem.readSize .q (base + BitVec.ofNat 64 p) := by
    rw [memory]
    apply leaf_memory_word_outside
    intro j
    simpa only [origin] using apart.literalsOutsideFrame p present j
  constructor
  · intro i
    rw [mask _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))]
    exact literals.bits i
  · intro i
    rw [mask _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))]
    exact literals.bytes i

theorem bitslice_entered_direction (s : Cpu) (live : s.ms = none) (apart : BitsliceLeafSeparation s) :
    let opened := execute leafEnterCode s
    opened.mem.readSize .q (opened.regs.get .rsi) = s.mem.readSize .q (s.regs.get .rsi) := by
  dsimp only
  rw [bitslice_leaf_enter s live, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
  exact leaf_memory_word_outside s _ apart.directionOutsideFrame

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem bitslice_leaf_effect (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 bitsliceOffset)
    (branches : BitsliceBranches base) (literals : BitsliceLiterals base s.mem)
    (separate : BitsliceLeafSeparation s) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let input := fun i : Fin 8 => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)
    let packed := if s.mem.readSize .q (s.regs.get .rsi) = 0#64 then bitslice input else unbitslice input
    let out := executeBitslice s
    out.mem = writeLanes (leafSaveMemory s) (s.regs.get .rdi) packed (List.finRange 8) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 ∧ out.ms = none ∧
      (∀ r, r = .rbx ∨ r = .rbp → out.regs.get r = s.regs.get r) ∧ out.regs.get .rax = 0#64 := by
  let entered := execute leafEnterCode s
  let ready := executeBitsliceCore entered
  have prologue := bitslice_leaf_enter s live
  have mem : entered.mem = leafSaveMemory s := congrArg Cpu.mem prologue
  have beforeReg (r : GPR) (other : .rsp ≠ r) : entered.regs.get r = s.regs.get r := by
    change (execute leafEnterCode s).regs.get r = _
    rw [prologue]
    exact Regs.get_set_ne _ _ _ _ other
  have beforeSP : entered.regs.get .rsp = leafStack s := by
    change (execute leafEnterCode s).regs.get .rsp = _
    rw [prologue]
    exact Regs.get_set_same s.regs .rsp (leafStack s)
  have beforePC : entered.rip = base + BitVec.ofNat 64 (bitsliceOffset + 8) := by
    change (execute leafEnterCode s).rip = _
    rw [prologue, pc, BitVec.add_assoc]
    rfl
  have beforeLive : entered.ms = none := (congrArg Cpu.ms prologue).trans live
  have input (i : Fin 8) : entered.mem.readSize .q (laneAddress (entered.regs.get .rdi) i) =
      s.mem.readSize .q (laneAddress (s.regs.get .rdi) i) := by
    rw [mem, beforeReg .rdi (by decide)]
    exact leaf_memory_word_outside s _ (separate.lanesOutsideFrame i)
  have masks := bitslice_entered_literals base s live pc literals separate
  obtain ⟨memory, kept, _, running, zero⟩ := bitslice_core_effect entered base beforeLive beforePC branches masks
  have frame : ready.regs.get .rsp = leafStack s := (kept .rsp (by decide) (by decide) (by decide +kernel)).trans beforeSP
  have data : ready.mem = writeLanes (leafSaveMemory s) (s.regs.get .rdi)
      (let words := fun i : Fin 8 => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)
       if s.mem.readSize .q (s.regs.get .rsi) = 0#64 then bitslice words else unbitslice words) (List.finRange 8) := by
    have inputs : (fun i : Fin 8 => entered.mem.readSize .q (laneAddress (entered.regs.get .rdi) i)) =
        fun i : Fin 8 => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i) := funext input
    rw [memory, inputs, bitslice_entered_direction s live separate, mem, beforeReg .rdi (by decide)]
  have word (i : Fin 5) : ready.mem.readSize .q (ready.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
      leafSavedWord s i := by
    rw [frame, data]
    exact (lane_stores_word_outside _ _ _ _ (separate.frameOutsideLanes i)).trans (leaf_saved_word s i)
  have link := word 4
  change ready.mem.readSize .q (ready.regs.get .rsp + 32#64) = s.mem.readSize .q (s.regs.get .rsp) at link
  have safe : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 32#64)) = true := by
    rwa [link]
  obtain ⟨sp, r15, r14, r13, r12, rip, outputMem, active⟩ :=
    leaf_leave_effect ready running safe
  dsimp only [executeBitslice]
  refine ⟨outputMem.trans data, rip.trans link, ?_, r12.trans (word 3), r13.trans (word 2),
    r14.trans (word 1), r15.trans (?_ : ready.mem.readSize .q (ready.regs.get .rsp) = _), active, ?_, (leaf_leave_keeps_rax ready running safe).trans zero⟩
  · rw [sp, frame, leafStack, show 40#64 = 32#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · have saved := word 0
    change ready.mem.readSize .q (ready.regs.get .rsp + 0#64) = _ at saved
    simpa only [BitVec.add_zero] using saved
  · intro r preserve
    have stable : r ≠ .rax ∧ r ≠ .rsi ∧ (∀ i : Fin 8, r ≠ transposeRegister i) ∧ .rsp ≠ r := by
      rcases preserve with rfl | rfl <;> decide +kernel
    exact (leaf_leave_keeps_reg ready running safe r preserve).trans
      ((kept r stable.1 stable.2.1 stable.2.2.1).trans (beforeReg r stable.2.2.2))

end Crypto.AES128CTR.X86_64
