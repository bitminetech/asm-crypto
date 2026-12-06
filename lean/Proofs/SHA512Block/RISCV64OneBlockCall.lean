import Proofs.SHA512Block.RISCV64BlockCore
import Proofs.SHA512Block.RISCV64BlockBoundaries

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (execute reservedStack savedBase frameSlotAddress savedOffset align_link)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell)
open Crypto.Reference.SHA512Block (Block State compress roundConstant)

def blockSaved (s : CPU) := execute (wideEnter 640) s
def blockInside (s : CPU) := execute oneBlockHeader (blockSaved s)
def blockFinished (s : CPU) := blockCore (blockInside s)
def blockBeforeReturn (s : CPU) := execute oneBlockTail (blockFinished s)
def runOneBlock (s : CPU) := execute (wideLeave 640) (blockBeforeReturn s)

def localBase (s : CPU) : Addr := reservedStack s 640
def outsideFrame (s : CPU) (p : Addr) : Prop := 752 ≤ (p - localBase s).toNat

structure OneBlockInput (s : CPU) (block : Block) : Prop where
  one : s.reg 12#5 = 1#64
  inputDisjoint : ∀ i < 128, outsideFrame s (s.reg 11#5 + BitVec.ofNat 64 i)
  hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i)
  tableDisjoint : ∀ i < 640, outsideFrame s (s.pc + 0x600#64 + BitVec.ofNat 64 i)
  inputWords : ∀ i : Fin 16, messageWord s.mem (s.reg 11#5) i.val = block.get i
  constants : ∀ i : Fin 80, s.mem.read64 (s.pc + 0x600#64 + wordOffset i.val) = roundConstant i
  returnEven : (s.reg 1#5).toNat % 2 = 0

theorem local_saved_base (s : CPU) : localBase s + 640#64 = savedBase s := by
  unfold localBase reservedStack savedBase
  change s.reg 2#5 - (640#64 + 112#64) + 640#64 = s.reg 2#5 - 112#64
  rw [BitVec.add_comm 640#64, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem saved_keeps (s : CPU) (r : Reg) (other : r ≠ 2#5) :
    (blockSaved s).reg r = s.reg r := by
  have registers := (wideEnter_effect s 640).1
  have same : (blockSaved s).reg r = (s.put 2#5 (localBase s)).reg r := by
    unfold CPU.reg
    rw [show (blockSaved s).regs = _ from registers]
    rfl
  rw [same]
  rw [Crypto.RISCV64.reg_put, if_neg other]
  split
  · rename_i z
    rw [z, Crypto.RISCV64.reg_zero]
  · rfl

private theorem saved_stack (s : CPU) : (blockSaved s).reg 2#5 = localBase s := by
  have registers := (wideEnter_effect s 640).1
  simp only [blockSaved, CPU.reg, registers]
  change (s.put 2#5 (localBase s)).reg 2#5 = _
  simp

private theorem saved_outside (s : CPU) (p : Addr) (hold : outsideFrame s p) :
    (blockSaved s).mem.cells p = s.mem.cells p := by
  have away : 8 * 13 ≤ (p - savedBase s).toNat := by
    by_contra! close
    let delta := (p - savedBase s).toNat
    have reconstructed : savedBase s + BitVec.ofNat 64 delta = p :=
      address_reconstruct (savedBase s) p
    rw [← local_saved_base, BitVec.add_assoc] at reconstructed
    have offset : 640#64 + BitVec.ofNat 64 delta = BitVec.ofNat 64 (640 + delta) :=
      (BitVec.ofNat_add 640 delta).symm
    rw [offset] at reconstructed
    change 752 ≤ (p - localBase s).toNat at hold
    change delta < 8 * 13 at close
    rw [← reconstructed, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hold
    omega
  have memory : (blockSaved s).mem = _ := (wideEnter_effect s 640).2
  rw [memory]
  exact writeWords_outside _ _ _ _ _ away

theorem blockInside_view (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (blockInside s).pc = s.pc + 0x40#64 ∧ (blockInside s).mem = (blockSaved s).mem ∧
      (blockInside s).reg 2#5 = localBase s ∧ (blockInside s).reg 10#5 = s.reg 10#5 ∧
      (blockInside s).reg 11#5 = s.reg 11#5 ∧ (blockInside s).reg 12#5 = 1#64 ∧
      (blockInside s).reg 25#5 = localBase s ∧ (blockInside s).reg 28#5 = 16#64 := by
  have code := oneBlockHeader_effect (blockSaved s) ((saved_keeps s 12#5 (by decide)).trans ready.one)
  have kept := code.2.2.2.2
  refine ⟨?_, code.2.2.2.1, (kept _ (by decide) (by decide)).trans (saved_stack s),
    (kept _ (by decide) (by decide)).trans (saved_keeps s _ (by decide)),
    (kept _ (by decide) (by decide)).trans (saved_keeps s _ (by decide)),
    (kept _ (by decide) (by decide)).trans ((saved_keeps s _ (by decide)).trans ready.one),
    code.1.trans (saved_stack s), code.2.1⟩
  change (execute oneBlockHeader (blockSaved s)).pc = _
  rw [code.2.2.1, show (blockSaved s).pc = s.pc + 56#64 from wideCompressorFrame_pc s,
    BitVec.add_assoc]
  rfl

private theorem same_inside_byte (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (p : Addr) (hold : outsideFrame s p) :
    (blockInside s).mem.read8 p = s.mem.read8 p := by
  rw [(blockInside_view s block ready).2.1]
  exact read8_of_cell _ (saved_outside s p hold)

private theorem same_inside_word (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (p : Addr) (hold : ∀ j : Fin 8, outsideFrame s (p + BitVec.ofNat 64 j.val)) :
    (blockInside s).mem.read64 p = s.mem.read64 p := by
  rw [(blockInside_view s block ready).2.1]
  exact read64_eq_of_cells _ (fun j => saved_outside s _ (hold j))

private theorem readInputBytes {m t : Crypto.RISCV64.Memory} (p : Addr) (n : Nat)
    (agree : ∀ i < n, m.read8 (p + BitVec.ofNat 64 i) = t.read8 (p + BitVec.ofNat 64 i)) :
    inputBytes m p n = inputBytes t p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have same : m.read8 p = t.read8 p := by simpa using agree 0 (by omega)
    have next (i : Nat) (fit : i < n) :
        m.read8 (p + 1#64 + BitVec.ofNat 64 i) = t.read8 (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]
      exact agree _ (by omega)
    simp only [inputBytes, same, ih _ next]

theorem blockInside_ready (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    CoreInput (blockInside s) block := by
  obtain ⟨pc, memory, sp, hash, input, _, schedule, count⟩ := blockInside_view s block ready
  have table : (blockInside s).pc + 0x5c0#64 = s.pc + 0x600#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  refine ⟨⟨?_⟩, count, schedule.trans sp.symm, ?_, ?_, ?_, ?_⟩
  · intro i fit
    rw [input, schedule]
    exact (by decide : 128 ≤ 752).trans (ready.inputDisjoint _ fit)
  · intro i
    rw [input, ← ready.inputWords i, messageWord, messageWord]
    congr 2
    apply readInputBytes
    intro j fit
    apply same_inside_byte s block ready
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact ready.inputDisjoint _ (by have := i.isLt; omega)
  · intro i fit
    rw [hash, sp]
    exact (by decide : 640 ≤ 752).trans (ready.hashDisjoint _ fit)
  · intro i fit
    rw [table, sp]
    exact (by decide : 640 ≤ 752).trans (ready.tableDisjoint _ fit)
  · intro i
    rw [table, ← ready.constants i]
    apply same_inside_word s block ready
    intro j
    rw [BitVec.add_assoc, wordOffset, ← BitVec.ofNat_add]
    exact ready.tableDisjoint _ (by have := i.isLt; have := j.isLt; omega)

theorem blockFinished_control (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (blockFinished s).pc = s.pc + 0x5be#64 ∧
      (blockFinished s).reg 2#5 = localBase s ∧ (blockFinished s).reg 10#5 = s.reg 10#5 ∧
      (blockFinished s).reg 12#5 = 1#64 := by
  obtain ⟨pc, _, stack, hash, _, blocks, _, _⟩ := blockInside_view s block ready
  have facts := blockCore_control (blockInside s) block (blockInside_ready s block ready)
  refine ⟨?_, facts.2.1.trans stack, facts.2.2.1.trans hash, facts.2.2.2.trans blocks⟩
  change (blockCore (blockInside s)).pc = _
  rw [facts.1, pc, BitVec.add_assoc]
  rfl

theorem frameSlot_survives (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (i : Fin 13) :
    (blockBeforeReturn s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  have hash := (blockInside_view s block ready).2.2.2.1
  have stack := (blockInside_view s block ready).2.2.1
  have tail := oneBlockTail_effect (blockFinished s) (blockFinished_control s block ready).2.2.2
  rw [show (blockBeforeReturn s).mem = (blockFinished s).mem from tail.2.2.1]
  have kept : (blockFinished s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (blockInside s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have position : (p - localBase s).toNat = 640 + 8 * i.val + j.val := by
      have fit := i.isLt
      have octet := j.isLt
      unfold p
      rw [← local_saved_base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
        ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add, address_delta,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    apply blockCore_outside (blockInside s) block (blockInside_ready s block ready)
    · change 640 ≤ (p - (blockInside s).reg 2#5).toNat
      rw [stack, position]
      omega
    · change 64 ≤ (p - (blockInside s).reg 10#5).toNat
      rw [hash]
      by_contra! clash
      let d := (p - s.reg 10#5).toNat
      have reconstruction := address_reconstruct (s.reg 10#5) p
      have away := ready.hashDisjoint d clash
      change 752 ≤ (s.reg 10#5 + BitVec.ofNat 64 d - localBase s).toNat at away
      rw [reconstruction, position] at away
      have := i.isLt
      have := j.isLt
      omega
  rw [kept, (blockInside_view s block ready).2.1]
  have saved := (wideEnter_effect s 640).2
  change (blockSaved s).mem.read64 _ = _
  rw [show (blockSaved s).mem = _ from saved]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)


set_option maxHeartbeats 4000000 in
private theorem hash_inside (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    inputHash (blockInside s) = inputHash s := by
  unfold inputHash
  rw [(blockInside_view s block ready).2.2.2.1]
  dsimp only
  congr 1
  all_goals
    apply same_inside_word s block ready
    intro j
    have octet := j.isLt
    first
    | exact ready.hashDisjoint j.val (by omega)
    | rw [BitVec.add_assoc]
      first
      | rw [← show BitVec.ofNat 64 8 = 8#64 from rfl]
      | rw [← show BitVec.ofNat 64 16 = 16#64 from rfl]
      | rw [← show BitVec.ofNat 64 24 = 24#64 from rfl]
      | rw [← show BitVec.ofNat 64 32 = 32#64 from rfl]
      | rw [← show BitVec.ofNat 64 40 = 40#64 from rfl]
      | rw [← show BitVec.ofNat 64 48 = 48#64 from rfl]
      | rw [← show BitVec.ofNat 64 56 = 56#64 from rfl]
      rw [← BitVec.ofNat_add]
      exact ready.hashDisjoint _ (by omega)

private theorem restore_sp (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (blockBeforeReturn s).reg 2#5 = localBase s := by
  have c := blockFinished_control s block ready
  exact ((oneBlockTail_effect _ c.2.2.2).2.2.2 _ (by decide)).trans c.2.1

theorem blockBeforeReturn_pc (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (blockBeforeReturn s).pc = s.pc + 0x5c4#64 := by
  have c := blockFinished_control s block ready
  change (execute oneBlockTail (blockFinished s)).pc = _
  rw [(oneBlockTail_effect _ c.2.2.2).2.1, c.1, BitVec.add_assoc]
  rfl

structure OneBlockResult (s out : CPU) (block : Block) : Prop where
  digest : ∀ i : Fin 8, out.mem.read64 (s.reg 10#5 + wordOffset i.val) =
    (compress block (inputHash s)).words.get i
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ p, outsideFrame s p → 64 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p

private theorem runOneBlock_memory (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (runOneBlock s).mem = (blockFinished s).mem := by
  have ctrl := blockFinished_control s block ready
  exact (wideLeave_effect (blockBeforeReturn s) 640).2.2.1.trans
    (oneBlockTail_effect (blockFinished s) ctrl.2.2.2).2.2.1

private theorem runOneBlock_digest (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (i : Fin 8) :
    (runOneBlock s).mem.read64 (s.reg 10#5 + wordOffset i.val) =
      (compress block (inputHash s)).words.get i := by
  have hash := (blockInside_view s block ready).2.2.2.1
  rw [runOneBlock_memory s block ready, ← hash, ← hash_inside s block ready]
  exact blockCore_reference (blockInside s) block (blockInside_ready s block ready) i

private theorem runOneBlock_stack (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (runOneBlock s).reg 2#5 = s.reg 2#5 := by
  have returned := (wideLeave_effect (blockBeforeReturn s) 640).1
  unfold runOneBlock
  rw [returned, restore_sp s block ready]
  exact BitVec.sub_add_cancel _ _

private theorem runOneBlock_returns (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    (runOneBlock s).pc = s.reg 1#5 := by
  have returned := (wideLeave_effect (blockBeforeReturn s) 640).2.1
  unfold runOneBlock
  rw [returned, restore_sp s block ready, show BitVec.ofNat 64 640 = 640#64 from rfl, local_saved_base]
  have saved := frameSlot_survives s block ready 0
  have ra : (blockBeforeReturn s).mem.read64 (savedBase s) = s.reg 1#5 := by simpa using saved
  rw [ra, align_link _ ready.returnEven]

private theorem runOneBlock_saved (s : CPU) (block : Block) (ready : OneBlockInput s block) (i : Fin 13) :
    (runOneBlock s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  have present : frameSlot i.val ∈ frameSlots := by
    have complete : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    rw [complete]
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  have returned := (wideLeave_effect (blockBeforeReturn s) 640).2.2.2
  unfold runOneBlock
  rw [returned _ present, frameSlotAddress, savedOffset, frameSlot_index i, restore_sp s block ready,
    BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 640 = 640#64 from rfl,
    local_saved_base]
  exact frameSlot_survives s block ready i

private theorem runOneBlock_outside (s : CPU) (block : Block) (ready : OneBlockInput s block)
    (p : Addr) (frame : outsideFrame s p) (digest : 64 ≤ (p - s.reg 10#5).toNat) :
    (runOneBlock s).mem.cells p = s.mem.cells p := by
  rw [runOneBlock_memory s block ready]
  have view := blockInside_view s block ready
  have stable : (blockFinished s).mem.cells p = (blockInside s).mem.cells p := by
    apply blockCore_outside (blockInside s) block (blockInside_ready s block ready)
    · rw [view.2.2.1]
      exact (by decide : 640 ≤ 752).trans frame
    · rw [view.2.2.2.1]
      exact digest
  rw [stable, view.2.1]
  exact saved_outside s p frame

theorem runOneBlock_result (s : CPU) (block : Block) (ready : OneBlockInput s block) :
    OneBlockResult s (runOneBlock s) block :=
  ⟨runOneBlock_digest s block ready, runOneBlock_stack s block ready, runOneBlock_returns s block ready,
    runOneBlock_saved s block ready, runOneBlock_outside s block ready⟩

end Crypto.SHA512Block.RISCV64
