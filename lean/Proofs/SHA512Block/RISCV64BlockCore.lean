import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64CompressionFrame
import Proofs.SHA512Block.RISCV64FeedForwardSail
import Proofs.SHA512Block.RISCV64RoundReference

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Memory)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.Reference.SHA512Block (State Block compress messageSchedule roundConstant)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (write64_cells_outside)

def scheduleStartCode : Op := scalar (.addi 28 0 64#64) 4

theorem scheduleStart_decodes :
    decodeChunk Crypto.SHA512Blocks.Image.RISCV64[30]! = some scheduleStartCode := by
  decide +kernel

def blockParsed (s : CPU) := loadWords s 16
def blockScheduleStart (s : CPU) := scheduleStartCode.step (blockParsed s)
def blockScheduled (s : CPU) := runSchedule 64 (blockScheduleStart s)
def blockRoundsStart (s : CPU) := execute roundEntryCode (blockScheduled s)
def blockRoundsDone (s : CPU) := runGroups 10 (blockRoundsStart s)
def blockCore (s : CPU) := execute (feedWords 8) (blockRoundsDone s)

structure CoreInput (s : CPU) (block : Block) : Prop where
  layout : InitialScheduleLayout s
  counter : s.reg 28#5 = 16#64
  stack : s.reg 25#5 = s.reg 2#5
  words : ∀ i : Fin 16, messageWord s.mem (s.reg 11#5) i.val = block.get i
  hashOutside : ∀ i < 64, 640 ≤ (s.reg 10#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat
  tableOutside : ∀ i < 640, 640 ≤ (s.pc + 0x5c6#64 + BitVec.ofNat 64 i - s.reg 2#5).toNat
  constants : ∀ i : Fin 80, s.mem.read64 (s.pc + 0x5c6#64 + wordOffset i.val) = roundConstant i

private theorem schedule_start_shape (s : CPU) :
    scheduleStartCode.step s = (s.advance 4).put 28#5 64#64 := by
  simp [scheduleStartCode, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

theorem scheduleStart_effect (s : CPU) :
    (scheduleStartCode.step s).reg 25#5 = s.reg 25#5 ∧
      (scheduleStartCode.step s).reg 28#5 = 64#64 ∧
      (scheduleStartCode.step s).reg 2#5 = s.reg 2#5 ∧
      (scheduleStartCode.step s).reg 10#5 = s.reg 10#5 ∧
      (scheduleStartCode.step s).pc = s.pc + 4#64 ∧
      (scheduleStartCode.step s).mem = s.mem := by
  rw [schedule_start_shape]
  simp (config := {decide := true})

private theorem extend_skip (n : Nat) (m : Memory) (a p : Addr)
    (outside : ∀ i < n, 8 ≤ (p - (a + wordOffset i)).toNat) :
    (extendMemorySchedule n m a).cells p = m.cells p := by
  induction n generalizing a m with
  | zero => rfl
  | succ n ih =>
    rw [extendMemorySchedule, ih]
    · have first := outside 0 (by omega)
      rw [show wordOffset 0 = 0#64 from rfl, BitVec.add_zero] at first
      exact write64_cells_outside _ _ _ _ first
    · intro i hi
      have moved : a + 8#64 + wordOffset i = a + wordOffset (i + 1) := by
        rw [BitVec.add_assoc]
        change a + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i)) = _
        rw [← BitVec.ofNat_add, wordOffset, Nat.mul_succ, Nat.add_comm 8]
      rw [moved]
      exact outside _ (by omega)

private theorem earlier_stack_offset (p base : Addr) (off : Nat) (fit : off ≤ 632)
    (outside : 640 ≤ (p - base).toNat) :
    8 ≤ (p - (base + BitVec.ofNat 64 off)).toNat := by
  by_contra! close
  let delta := (p - (base + BitVec.ofNat 64 off)).toNat
  have eq := Crypto.ARM64.Imported.address_reconstruct (base + BitVec.ofNat 64 off) p
  change base + BitVec.ofNat 64 off + BitVec.ofNat 64 delta = p at eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  rw [← eq, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by change delta < 8 at close; omega)] at outside
  change delta < 8 at close
  omega

attribute [local irreducible] loadWords runSchedule roundEntryCode runGroups feedWords

theorem blockScheduled_memory (s : CPU) (block : Block) (ready : CoreInput s block) :
    StoredSchedule (blockScheduled s).mem (s.reg 2#5) (messageSchedule block) ∧
      (∀ p, 640 ≤ (p - s.reg 2#5).toNat → (blockScheduled s).mem.cells p = s.mem.cells p) := by
  let initial := blockParsed s
  let begin := blockScheduleStart s
  have loader := loadWords_effect s ready.layout ready.counter 16 (by decide)
  have prepared := scheduleStart_effect initial
  have ptr : begin.reg 25#5 = s.reg 2#5 + 128#64 := by
    show (scheduleStartCode.step initial).reg 25#5 = _
    rw [prepared.1, show initial.reg 25#5 = _ from loader.target, ready.stack]
    rfl
  have words : StoredSchedule begin.mem (s.reg 2#5) block.toArray := by
    change StoredSchedule (scheduleStartCode.step initial).mem _ _
    rw [prepared.2.2.2.2.2, ← ready.stack]
    exact loadWords_stored s block ready.layout ready.counter ready.words
  have ext := (runSchedule_effect 64 begin (by decide) prepared.2.1).1
  have memory : (blockScheduled s).mem =
      extendMemorySchedule 64 begin.mem (s.reg 2#5 + 128#64) := ext.trans (congrArg _ ptr)
  refine ⟨memory ▸ extendSeedSchedule block begin.mem (s.reg 2#5) words, ?_⟩
  intro p outside
  rw [memory]
  have term (i : Nat) (inRange : i < 64) :
      8 ≤ (p - ((s.reg 2#5 + 128#64) + wordOffset i)).toNat := by
    rw [BitVec.add_assoc]
    change 8 ≤ (p - (s.reg 2#5 + (BitVec.ofNat 64 128 + BitVec.ofNat 64 (8 * i)))).toNat
    rw [← BitVec.ofNat_add]
    exact earlier_stack_offset _ _ _ (by omega) outside
  rw [extend_skip _ _ _ _ term]
  change (scheduleStartCode.step initial).mem.cells p = _
  rw [prepared.2.2.2.2.2, show initial.mem = _ from loader.memory, ready.stack]
  exact writeWords_outside _ _ _ _ _ (by omega)

theorem blockScheduled_control (s : CPU) (block : Block) (ready : CoreInput s block) :
    (blockScheduled s).pc = s.pc + 0x90#64 ∧
      (blockScheduled s).reg 2#5 = s.reg 2#5 ∧ (blockScheduled s).reg 10#5 = s.reg 10#5 := by
  let initial := blockParsed s
  let begin := blockScheduleStart s
  have loader := loadWords_effect s ready.layout ready.counter 16 (by decide)
  have prepared := scheduleStart_effect initial
  have ph := runSchedule_effect 64 begin (by decide) prepared.2.1
  have pc : (blockScheduled s).pc = begin.pc + 0x6a#64 := ph.2.2.2
  have addr : begin.pc = s.pc + 0x26#64 := by
    change (scheduleStartCode.step initial).pc = _
    rw [prepared.2.2.2.2.1, show initial.pc = s.pc + 0x22#64 from loader.pc, BitVec.add_assoc]
    rfl
  have preserve := schedule_keeps_call begin 64
  have saved := input_keeps s 16
  refine ⟨?_, preserve.1.trans (prepared.2.2.1.trans saved.1),
    preserve.2.1.trans (prepared.2.2.2.1.trans saved.2.1)⟩
  rw [pc, addr, BitVec.add_assoc]
  rfl

private theorem read_original (s : CPU) (block : Block) (ready : CoreInput s block)
    (p : Addr) (hold : ∀ j : Fin 8, 640 ≤ (p + BitVec.ofNat 64 j.val - s.reg 2#5).toNat) :
    (blockScheduled s).mem.read64 p = s.mem.read64 p :=
  read64_eq_of_cells _ (fun j => (blockScheduled_memory s block ready).2 _ (hold j))

theorem blockCore_reference (s : CPU) (block : Block) (ready : CoreInput s block) (i : Fin 8) :
    (blockCore s).mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) =
      (compress block (inputHash s)).words.get i := by
  let start := blockRoundsStart s
  let done := blockRoundsDone s
  have ctrl := blockScheduled_control s block ready
  have entry := roundEntry_effect (blockScheduled s)
  have beforeHash : (blockScheduled s).reg 10#5 = s.reg 10#5 := ctrl.2.2
  have preservedHash (i : Nat) (inside : i < 8) :
      (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset i) =
        s.mem.read64 (s.reg 10#5 + wordOffset i) := by
    apply read_original s block ready
    intro j
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact ready.hashOutside _ (by have := j.isLt; omega)
  have initialHash : inputHash (blockScheduled s) = inputHash s := by
    unfold inputHash
    rw [beforeHash]
    simpa only [wordOffset, Nat.reduceMul, BitVec.add_zero] using
      (show (⟨(blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 0),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 1),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 2),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 3),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 4),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 5),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 6),
        (blockScheduled s).mem.read64 (s.reg 10#5 + wordOffset 7)⟩ : State) =
        ⟨s.mem.read64 (s.reg 10#5 + wordOffset 0), s.mem.read64 (s.reg 10#5 + wordOffset 1),
          s.mem.read64 (s.reg 10#5 + wordOffset 2), s.mem.read64 (s.reg 10#5 + wordOffset 3),
          s.mem.read64 (s.reg 10#5 + wordOffset 4), s.mem.read64 (s.reg 10#5 + wordOffset 5),
          s.mem.read64 (s.reg 10#5 + wordOffset 6), s.mem.read64 (s.reg 10#5 + wordOffset 7)⟩ by
          congr 1 <;> apply preservedHash <;> decide)
  have original : workingState start = inputHash s := entry.1.trans initialHash
  have mem : start.mem = (blockScheduled s).mem := entry.2.1
  have message : start.reg 25#5 = s.reg 2#5 := entry.2.2.2.2.1.trans ctrl.2.1
  have table : start.reg 24#5 = s.pc + 0x5c6#64 := by
    have ptr : start.reg 24#5 = (blockScheduled s).pc + 0x536#64 := entry.2.2.2.1
    rw [ptr, ctrl.1, BitVec.add_assoc]
    rfl
  have count : start.reg 26#5 = 10#64 := entry.2.2.2.2.2.1
  have scheduled : ∀ i : Fin 80, start.mem.read64 (start.reg 25#5 + wordOffset i.val) =
      (messageSchedule block)[i.val]! := by
    intro j
    rw [mem, message]
    apply (blockScheduled_memory s block ready).1
    have size : (messageSchedule block).size = 80 := schedulePrefix_size block 64
    rw [size]
    exact j.isLt
  have pool : ∀ i : Fin 80, start.mem.read64 (start.reg 24#5 + wordOffset i.val) = roundConstant i := by
    intro j
    rw [mem, table, ← ready.constants j]
    apply read_original s block ready
    intro k
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact ready.tableOutside _ (by have := j.isLt; have := k.isLt; omega)
  have result : (workingState start).addWords (workingState done) = compress block (workingState start) :=
    eighty_rounds_reference start block count scheduled pool
  have hashPointer : done.reg 10#5 = s.reg 10#5 :=
    (rounds_keep_call start 10).2.1.trans (entry.2.2.2.2.2.2.2.1.trans ctrl.2.2)
  have unchanged : done.mem = (blockScheduled s).mem :=
    (congrArg ReadCursor.memory (runGroups_effect 10 start (by decide) count).1).trans mem
  have initial' : inputHash done = inputHash s := by
    rw [← initialHash]
    unfold inputHash
    rw [hashPointer, ctrl.2.2, unchanged]
  have digest : digestPointer done = s.reg 10#5 := hashPointer
  have out := feedForward_reference done i
  rw [digest, initial', ← original, result, original] at out
  exact out


theorem blockScheduleStart_ready (s : CPU) (block : Block) (ready : CoreInput s block) :
    (blockScheduleStart s).reg 28#5 = 64#64 ∧
      (blockScheduleStart s).reg 25#5 = s.reg 2#5 + 128#64 ∧
      StoredSchedule (blockScheduleStart s).mem (s.reg 2#5) block.toArray := by
  let initial := blockParsed s
  have loader := loadWords_effect s ready.layout ready.counter 16 (by decide)
  have prepared := scheduleStart_effect initial
  refine ⟨prepared.2.1, ?_, ?_⟩
  · change (scheduleStartCode.step initial).reg 25#5 = _
    rw [prepared.1, show initial.reg 25#5 = _ from loader.target, ready.stack]
    rfl
  · change StoredSchedule (scheduleStartCode.step initial).mem _ _
    rw [prepared.2.2.2.2.2, ← ready.stack]
    exact loadWords_stored s block ready.layout ready.counter ready.words


private theorem scheduleStart_preserves (s : CPU) (r : Crypto.RISCV64.Reg)
    (other : r ≠ 28#5) : (scheduleStartCode.step s).reg r = s.reg r := by
  rw [schedule_start_shape, Crypto.RISCV64.reg_put, if_neg other, Crypto.RISCV64.reg_advance]
  split
  · rename_i z
    rw [z, Crypto.RISCV64.reg_zero]
  · rfl

private theorem groups_memory (initial : CPU) (index : initial.reg 26#5 = 10#64) :
    (runGroups 10 initial).mem = initial.mem := by
  have ran := runGroups_effect 10 initial (by decide) index
  exact congrArg ReadCursor.memory ran.1

theorem blockRoundsDone_memory (s : CPU) :
    (blockRoundsDone s).mem = (blockScheduled s).mem := by
  have start := roundEntry_effect (blockScheduled s)
  exact (groups_memory (blockRoundsStart s) start.2.2.2.2.2.1).trans start.2.1

theorem blockRoundsDone_control (s : CPU) (block : Block) (ready : CoreInput s block) :
    (blockRoundsDone s).pc = s.pc + 0x52e#64 ∧
      (blockRoundsDone s).reg 2#5 = s.reg 2#5 ∧ (blockRoundsDone s).reg 10#5 = s.reg 10#5 ∧
      (blockRoundsDone s).reg 12#5 = s.reg 12#5 := by
  let before := blockScheduled s
  let start := blockRoundsStart s
  have stage := blockScheduled_control s block ready
  have entry := roundEntry_effect before
  have known := runGroups_effect 10 start (by decide) entry.2.2.2.2.2.1
  have controls := rounds_keep_call start 10
  have blocks : before.reg 12#5 = s.reg 12#5 :=
    (schedule_keeps_call (blockScheduleStart s) 64).2.2.1.trans
      ((scheduleStart_preserves (blockParsed s) 12#5 (by decide)).trans (input_keeps s 16).2.2.1)
  refine ⟨?_, controls.1.trans (entry.2.2.2.2.2.2.1.trans stage.2.1),
    controls.2.1.trans (entry.2.2.2.2.2.2.2.1.trans stage.2.2),
    controls.2.2.1.trans (entry.2.2.2.2.2.2.2.2.trans blocks)⟩
  have last : (blockRoundsDone s).pc = start.pc + 0x476#64 := known.2.2.2
  have read : start.pc = before.pc + 40#64 := entry.2.2.1
  rw [last, read, show before.pc = _ from stage.1, BitVec.add_assoc, BitVec.add_assoc]
  rfl

attribute [local semireducible] feedWords

set_option maxRecDepth 8192 in
theorem blockCore_control (s : CPU) (block : Block) (ready : CoreInput s block) :
    (blockCore s).pc = s.pc + 0x57e#64 ∧ (blockCore s).reg 2#5 = s.reg 2#5 ∧
      (blockCore s).reg 10#5 = s.reg 10#5 ∧ (blockCore s).reg 12#5 = s.reg 12#5 := by
  let last := blockRoundsDone s
  have ctrl := blockRoundsDone_control s block ready
  have feed := feedWords_effect last 8 (by decide)
  have linear : (feedWords 8).all Op.linear = true := by
    exact (show (feedWords 8).all Op.linear = true by decide +kernel)
  have width : ((feedWords 8).map Op.width).sum = 80 := by decide +kernel
  refine ⟨?_, (feed.registers _ (by decide)).trans ctrl.2.1,
    (feed.registers _ (by decide)).trans ctrl.2.2.1,
    (feed.registers _ (by decide)).trans ctrl.2.2.2⟩
  change (execute (feedWords 8) last).pc = _
  rw [run_linear_pc _ _ linear, width, show last.pc = _ from ctrl.1, BitVec.add_assoc]
  rfl

theorem blockCore_outside (s : CPU) (block : Block) (ready : CoreInput s block)
    (p : Addr) (scratch : 640 ≤ (p - s.reg 2#5).toNat) (digest : 64 ≤ (p - s.reg 10#5).toNat) :
    (blockCore s).mem.cells p = s.mem.cells p := by
  let last := blockRoundsDone s
  have ctrl := blockRoundsDone_control s block ready
  have feed := feedWords_effect last 8 (by decide)
  have ptr : digestPointer last = s.reg 10#5 := ctrl.2.2.1
  unfold blockCore
  rw [feed.memory, ptr]
  exact (writeWords_outside _ _ _ _ _ digest).trans
    ((congrArg (fun m : Memory => m.cells p) (blockRoundsDone_memory s)).trans
      ((blockScheduled_memory s block ready).2 _ scratch))

end Crypto.SHA512Block.RISCV64
