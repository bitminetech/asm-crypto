import Proofs.SHA512Blocks.RISCV64CompressionTrace
import Proofs.SHA512OneShot.RISCV64BlockLoopFrame
import Reference.SHA512Digest
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Memory)
open Crypto.Reference.SHA512Block (Block compress roundConstant)
open Crypto.SHA512Block.RISCV64
open Crypto.Poly1305.RISCV64 (execute align_link frameSlotAddress savedOffset savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (address_delta address_reconstruct read8_of_cell)

open Crypto.SHA512OneShot.RISCV64

def localBase (s : CPU) : Addr := reservedStack s 640
def outsideFrame (s : CPU) (p : Addr) : Prop := 752 ≤ (p - localBase s).toNat

theorem local_saved_base (s : CPU) : localBase s + 640#64 = savedBase s := by
  unfold localBase reservedStack savedBase
  change s.reg 2#5 - (640#64 + 112#64) + 640#64 = s.reg 2#5 - 112#64
  rw [BitVec.add_comm 640#64, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem positioned_memory (s : CPU) (n : Nat) :
    (positioned s n).mem = (computed s n).mem := by
  unfold positioned
  rw [statusWrite_effect]
  rfl

private theorem positioned_stack (s : CPU) (n : Nat) :
    (positioned s n).reg 2#5 = (computed s n).reg 2#5 := by
  unfold positioned
  rw [statusWrite_effect, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put, if_neg (by decide)]
  rfl

theorem returned_status (s : CPU) (n : Nat) : (returned s n).reg 10#5 = 0#64 := by
  change (execute (wideLeave 640) (positioned s n)).reg 10#5 = _
  rw [Crypto.Poly1305.RISCV64.execute_keeps_register _ _ _ (by decide +kernel)]
  unfold positioned
  rw [statusWrite_effect, Crypto.RISCV64.reg_advance]
  simp

theorem afterGate_stack (s : CPU) : (gated s).reg 2#5 = localBase s := by
  unfold gated counted
  rw [blockGate_effect, Crypto.RISCV64.reg_advance, countLoad_effect,
    Crypto.RISCV64.reg_put, if_neg (by decide), Crypto.RISCV64.reg_advance]
  have enter := (wideEnter_effect s 640).1
  change (saved s).reg 2#5 = localBase s
  unfold CPU.reg
  rw [show (saved s).regs = _ from enter]
  change (s.put 2#5 (localBase s)).reg 2#5 = localBase s
  simp

theorem afterGate_hash (s : CPU) : (gated s).reg 10#5 = s.reg 10#5 := by
  unfold gated counted
  rw [blockGate_effect, Crypto.RISCV64.reg_advance, countLoad_effect,
    Crypto.RISCV64.reg_put, if_neg (by decide), Crypto.RISCV64.reg_advance]
  have enter := (wideEnter_effect s 640).1
  change (saved s).reg 10#5 = s.reg 10#5
  unfold CPU.reg
  rw [show (saved s).regs = _ from enter]
  change (s.put 2#5 (localBase s)).reg 10#5 = s.reg 10#5
  simp (config := {decide := true})

private theorem afterGate_memory (s : CPU) : (gated s).mem = (saved s).mem := by
  unfold gated counted
  rw [blockGate_effect, countLoad_effect]
  rfl

set_option maxRecDepth 8192 in
theorem runCompressor_stack (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopInputs blocks (gated s))
    (count : (gated s).reg 12#5 = BitVec.ofNat 64 blocks.length) :
    (returned s blocks.length).reg 2#5 = s.reg 2#5 := by
  have finished := runBlocks_progress _ _ ready fit count
  have sp : (computed s blocks.length).reg 2#5 = localBase s :=
    finished.stack.trans (afterGate_stack s)
  unfold returned
  rw [(wideLeave_effect (positioned s blocks.length) 640).1, positioned_stack, sp]
  exact BitVec.sub_add_cancel _ _

theorem hashWord (s : CPU) (i : Fin 8) :
    (inputHash s).words.get i = s.mem.read64 (s.reg 10#5 + wordOffset i.val) := by
  fin_cases i <;> simp [inputHash, Crypto.Reference.SHA512Block.State.words, wordOffset] <;> rfl

set_option maxRecDepth 8192 in
theorem runCompressor_digest (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopInputs blocks (gated s))
    (count : (gated s).reg 12#5 = BitVec.ofNat 64 blocks.length) (i : Fin 8) :
    (returned s blocks.length).mem.read64 (s.reg 10#5 + wordOffset i.val) =
      (blocks.foldl (fun state block => compress block state) (inputHash (gated s))).words.get i := by
  have hash := runBlocks_hash blocks (gated s) ready fit count
  have kept := runBlocks_progress _ _ ready fit count
  have ctx : (computed s blocks.length).reg 10#5 = s.reg 10#5 :=
    kept.context.trans (afterGate_hash s)
  unfold returned
  rw [(wideLeave_effect (positioned s blocks.length) 640).2.2.1, positioned_memory, ← ctx]
  rw [← hashWord]
  exact congrArg (fun state => state.words.get i) hash

private theorem savedOutside (s : CPU) (p : Addr) (frame : outsideFrame s p) :
    (saved s).mem.cells p = s.mem.cells p := by
  have away : 8 * 13 ≤ (p - savedBase s).toNat := by
    by_contra! close
    let delta := (p - savedBase s).toNat
    have reconstructed : savedBase s + BitVec.ofNat 64 delta = p :=
      address_reconstruct (savedBase s) p
    rw [← local_saved_base, BitVec.add_assoc,
      show 640#64 + BitVec.ofNat 64 delta = BitVec.ofNat 64 (640 + delta) from
        (BitVec.ofNat_add 640 delta).symm] at reconstructed
    change 752 ≤ (p - localBase s).toNat at frame
    change delta < 8 * 13 at close
    rw [← reconstructed, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at frame
    omega
  rw [show (saved s).mem = _ from (wideEnter_effect s 640).2]
  exact writeWords_outside _ _ _ _ _ away

theorem returned_zero_outside_frame (s : CPU) (p : Addr) (away : outsideFrame s p) :
    (returned s 0).mem.cells p = s.mem.cells p := by
  have returnMemory : (returned s 0).mem = (computed s 0).mem :=
    (wideLeave_effect _ 640).2.2.1.trans (positioned_memory _ _)
  rw [returnMemory]
  change (gated s).mem.cells p = s.mem.cells p
  rw [afterGate_memory]
  exact savedOutside s p away

set_option maxRecDepth 8192 in
theorem runCompressor_outside (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopInputs blocks (gated s))
    (count : (gated s).reg 12#5 = BitVec.ofNat 64 blocks.length)
    (p : Addr) (frame : outsideFrame s p) (digest : 64 ≤ (p - s.reg 10#5).toNat) :
    (returned s blocks.length).mem.cells p = s.mem.cells p := by
  have finished := runBlocks_progress _ _ ready fit count
  have outside := finished.outside p (by rw [afterGate_stack]; exact (by decide : 640 ≤ 752).trans frame)
    (by rwa [afterGate_hash])
  have observed : (computed s blocks.length).mem.cells p = (saved s).mem.cells p := by
    rw [show (computed s blocks.length).mem.cells p = _ from outside, afterGate_memory]
  have returnMemory : (returned s blocks.length).mem = (computed s blocks.length).mem :=
    (wideLeave_effect _ 640).2.2.1.trans (positioned_memory _ _)
  rw [returnMemory, observed, savedOutside s p frame]

set_option maxRecDepth 8192 in
theorem frameSlot_survives (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopInputs blocks (gated s))
    (count : (gated s).reg 12#5 = BitVec.ofNat 64 blocks.length)
    (hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i))
    (i : Fin 13) :
    (computed s blocks.length).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
  have finished := runBlocks_progress _ _ ready fit count
  have slotPreserved : (computed s blocks.length).mem.read64
      (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (gated s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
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
    apply finished.outside
    · change 640 ≤ (p - (gated s).reg 2#5).toNat
      rw [afterGate_stack, position]
      omega
    · change 64 ≤ (p - (gated s).reg 10#5).toNat
      rw [afterGate_hash]
      by_contra! clash
      let d := (p - s.reg 10#5).toNat
      have reconstruction := address_reconstruct (s.reg 10#5) p
      have away := hashDisjoint d clash
      change 752 ≤ (s.reg 10#5 + BitVec.ofNat 64 d - localBase s).toNat at away
      rw [reconstruction, position] at away
      have := i.isLt
      have := j.isLt
      omega
  rw [slotPreserved, afterGate_memory, show (saved s).mem = _ from (wideEnter_effect s 640).2]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

set_option maxRecDepth 8192 in
theorem runCompressor_returns (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopInputs blocks (gated s))
    (count : (gated s).reg 12#5 = BitVec.ofNat 64 blocks.length)
    (hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i))
    (returnEven : (s.reg 1#5).toNat % 2 = 0) :
    (returned s blocks.length).pc = s.reg 1#5 := by
  have finished := runBlocks_progress _ _ ready fit count
  have sp : (computed s blocks.length).reg 2#5 = localBase s :=
    finished.stack.trans (afterGate_stack s)
  have saved := frameSlot_survives s blocks fit ready count hashDisjoint 0
  have ra : (computed s blocks.length).mem.read64 (savedBase s) = s.reg 1#5 := by simpa using saved
  unfold returned
  rw [(wideLeave_effect (positioned s blocks.length) 640).2.1, positioned_stack, positioned_memory, sp,
    show BitVec.ofNat 64 640 = 640#64 from rfl, local_saved_base, ra, align_link _ returnEven]

set_option maxRecDepth 8192 in
theorem runCompressor_saved (s : CPU) (blocks : List Block)
    (fit : blocks.length < 2 ^ 64) (ready : LoopInputs blocks (gated s))
    (count : (gated s).reg 12#5 = BitVec.ofNat 64 blocks.length)
    (hashDisjoint : ∀ i < 64, outsideFrame s (s.reg 10#5 + BitVec.ofNat 64 i))
    (i : Fin 13) :
    (returned s blocks.length).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  have present : frameSlot i.val ∈ frameSlots := by
    have complete : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    rw [complete]
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
  have finished := runBlocks_progress _ _ ready fit count
  have sp : (computed s blocks.length).reg 2#5 = localBase s :=
    finished.stack.trans (afterGate_stack s)
  unfold returned
  rw [(wideLeave_effect (positioned s blocks.length) 640).2.2.2 _ present,
    frameSlotAddress, savedOffset, frameSlot_index i, positioned_stack, positioned_memory, sp,
    BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 640 = 640#64 from rfl, local_saved_base]
  exact frameSlot_survives s blocks fit ready count hashDisjoint i

theorem counted_register (s : CPU) (r : Reg) (notStack : r ≠ 2#5)
    (notCount : r ≠ 12#5) : (counted s).reg r = s.reg r := by
  by_cases zero : r = (0 : Reg)
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  have written := (wideEnter_effect s 640).1
  unfold counted
  rw [countLoad_effect, Crypto.RISCV64.reg_put, if_neg notCount, Crypto.RISCV64.reg_advance]
  rw [if_neg zero]
  unfold CPU.reg
  rw [show (saved s).regs = _ from written]
  change (s.put 2#5 (localBase s)).reg r = s.reg r
  rw [Crypto.RISCV64.reg_put, if_neg notStack, if_neg zero]

theorem gated_register (s : CPU) (r : Reg) (notStack : r ≠ 2#5)
    (notCount : r ≠ 12#5) : (gated s).reg r = s.reg r := by
  unfold gated
  rw [blockGate_effect, Crypto.RISCV64.reg_advance]
  exact counted_register s r notStack notCount

private theorem saved_count_pointer (s : CPU) : (saved s).reg 12#5 = s.reg 12#5 := by
  change (saved s).regs[12] = s.regs[12]
  rw [show (saved s).regs = _ from (wideEnter_effect s 640).1]
  change (s.put 2#5 (localBase s)).reg 12#5 = s.reg 12#5
  simp

theorem counted_value (s : CPU)
    (countApart : ∀ k < 8, outsideFrame s (s.reg 12#5 + BitVec.ofNat 64 k)) :
    (counted s).reg 12#5 = s.mem.read64 (s.reg 12#5) := by
  unfold counted
  rw [countLoad_effect, Crypto.RISCV64.reg_put, if_pos rfl, saved_count_pointer]
  apply read64_eq_of_cells
  exact fun k => savedOutside s _ (countApart k.val k.isLt)

theorem gated_value (s : CPU)
    (countApart : ∀ k < 8, outsideFrame s (s.reg 12#5 + BitVec.ofNat 64 k)) :
    (gated s).reg 12#5 = s.mem.read64 (s.reg 12#5) := by
  unfold gated
  rw [blockGate_effect, Crypto.RISCV64.reg_advance]
  exact counted_value s countApart

theorem gated_constantsAt (s : CPU) (active : (counted s).reg 12#5 ≠ 0#64) :
    constantsAt (gated s) = s.pc + 1544#64 := by
  unfold constantsAt gated
  rw [blockGate_effect, if_neg active, Crypto.RISCV64.pc_advance]
  unfold counted
  rw [countLoad_effect, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    show (saved s).pc = s.pc + 56#64 from wideCompressorFrame_pc s]
  simp only [BitVec.add_assoc]
  rfl

theorem gated_read64 (s : CPU) (p : Addr)
    (apart : ∀ k < 8, outsideFrame s (p + BitVec.ofNat 64 k)) :
    (gated s).mem.read64 p = s.mem.read64 p := by
  rw [afterGate_memory]
  apply read64_eq_of_cells
  exact fun k => savedOutside s _ (apart k.val k.isLt)

theorem gated_read8 (s : CPU) (p : Addr) (apart : outsideFrame s p) :
    (gated s).mem.read8 p = s.mem.read8 p := by
  rw [afterGate_memory]
  exact read8_of_cell _ (savedOutside s _ apart)

end Crypto.SHA512Blocks.RISCV64
