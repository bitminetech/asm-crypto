import Proofs.Secp256k1ModPow.X86Seed
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region KeepsBorrowed)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory pushedMemory savedBase savedOffset)
open Crypto.P256.ModPow (referenceBytes)
open Crypto.P256.ModMul (NumberBytes)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X86_64 (savedReg)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

namespace Invocation
variable {base : Val} (c : Invocation base)

attribute [local irreducible] opened loopStart loopEnd

theorem loop_stack : c.loopEnd.regs.get .rsp = c.cpu.regs.get .rsp - 152#64 :=
  c.loop_completed.stack.trans ((c.entered.retained .rsp (by decide) (by decide)).trans c.opened_state.stack)

theorem loop_dest : c.loopEnd.regs.get .rbx = (destination c.cpu).base :=
  c.loop_completed.dest.trans ((c.entered.retained .rbx (by decide) (by decide)).trans c.opened_state.output)

theorem loop_pc : c.loopEnd.rip = base + 214#64 := by
  rw [c.loop_completed.pc, if_pos (by decide : 0 < 256), c.loop_start_pc, BitVec.add_assoc]
  rfl

theorem loop_area : workArea c.loopEnd = workArea (opened c.cpu) := by
  have same : workArea c.loopEnd = workArea c.loopStart := by
    simp only [workArea, c.loop_completed.stack]
  exact same.trans c.ready_area

theorem loop_result_inside (p : Val) (hit : (resultSlot c.loopEnd).Contains p) : (stack c.cpu).Contains p := by
  unfold resultSlot at hit
  rw [c.loop_area] at hit
  exact c.result_slot_inside p hit

theorem output_separation : OutputSeparation c.loopEnd := by
  intro i fits j
  let p := c.loopEnd.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val
  have inside : (resultSlot c.loopEnd).Contains p := by
    have address : p = (resultSlot c.loopEnd).base + BitVec.ofNat 64 (8 * i + j.val) := by
      simp only [p, result_slot_base, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact caller_region_contains_offset _ c.loop_completed.ready.layout.result_valid _ (by
      change 8 * i + j.val < 32
      have := j.isLt
      omega)
  have outside : ¬(destination c.cpu).Contains p := fun h => c.frameResult p ⟨c.loop_result_inside p inside, h⟩
  rw [c.loop_dest]
  exact caller_outside_delta _ c.result.extent p outside

theorem loop_byte (p : Val) (away : ¬(stack c.cpu).Contains p) : c.loopEnd.mem.read p = c.cpu.mem.read p := by
  refine (c.loop_completed.frame p ?_ ?_ ?_).trans (c.ready_byte p away)
  · exact fun hit => away (c.area_inside p (c.ready_area ▸ c.ready_layout.stack_in p hit))
  · exact fun hit => away (c.result_slot_inside p (c.ready_result ▸ hit))

  · exact fun h => away (c.area_inside p (c.ready_area ▸ regionSlice_inside _ 120 32 c.ready_layout.area
      (by change 152 ≤ 152; decide) p h))

theorem output_byte (p : Val) (away : ¬(destination c.cpu).Contains p) :
    (outputMemory c.loopEnd).read p = c.loopEnd.mem.read p := by
  unfold outputMemory
  rw [c.loop_dest]
  exact four_writes_outside _ (destination c.cpu) c.result.extent (by decide : 32 ≤ 32) _ p away

theorem return_word :
    (outputMemory c.loopEnd).readSize .q (c.loopEnd.regs.get .rsp + 152#64) =
      c.cpu.mem.readSize .q (returnSlot c.cpu).base := by
  rw [c.loop_stack, BitVec.sub_add_cancel, ← show (returnSlot c.cpu).base = c.cpu.regs.get .rsp from rfl]
  have frame (p : Val) (hit : (returnSlot c.cpu).Contains p) :
      (outputMemory c.loopEnd).read p = c.cpu.mem.read p :=
    (c.output_byte p (fun h => c.resultLink p ⟨h, hit⟩)).trans
      (c.loop_byte p (fun h => c.frameLink p ⟨h, hit⟩))
  have taken := read_word_of_agreement c.cpu.mem (outputMemory c.loopEnd) (returnSlot c.cpu) c.link.extent
    frame 0 (by decide : 0 + 8 ≤ 8)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using taken

theorem saved_byte (p : Val) (within : (spillRegion c.cpu).Contains p) :
    (outputMemory c.loopEnd).read p = (pushedMemory c.cpu 6).read p := by
  have separate := regionSlices_disjoint (stack c.cpu) 0 152 160 48 c.stackValid (by decide)
    (by change 208 ≤ 208; decide)
  have away : ¬(workArea (opened c.cpu)).Contains p := by
    rw [c.area_open]
    exact fun hit => separate p ⟨hit, within⟩
  have startArea : ¬(workArea c.loopStart).Contains p := fun h => away (c.ready_area ▸ h)
  have inputAway : ¬(inputSlot (opened c.cpu)).Contains p :=
    fun h => away (regionSlice_inside _ 56 32 c.opened_layout.area (by change 88 ≤ 152; decide) _ h)
  have resultAway : ¬(resultSlot (opened c.cpu)).Contains p :=
    fun h => away (regionSlice_inside _ 88 32 c.opened_layout.area (by change 120 ≤ 152; decide) _ h)
  have out := c.output_byte p (fun h => c.frameResult p ⟨c.save_inside p within, h⟩)
  have loop := c.loop_completed.frame p
    (fun h => startArea (c.ready_layout.stack_in p h)) (fun h => resultAway (c.ready_result ▸ h))
    (fun h => startArea (regionSlice_inside _ 120 32 c.ready_layout.area (by change 152 ≤ 152; decide) p h))
  exact out.trans (loop.trans ((c.initialized_byte p inputAway resultAway).trans
    (congrArg (fun m : Mem => m.read p) c.opened_state.memory)))

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2600000 in
theorem saved_word (i : Fin 6) :
    (outputMemory c.loopEnd).readSize .q (c.loopEnd.regs.get .rsp + 104#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      c.cpu.regs.get (savedReg i) := by
  have start : c.loopEnd.regs.get .rsp + 104#64 = (spillRegion c.cpu).base := by
    rw [c.loop_stack, c.save_base]
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have fits : savedOffset i + 8 ≤ (spillRegion c.cpu).bytes := by
    change 8 * (5 - i.val) + 8 ≤ 48
    omega
  have read := read_word_of_agreement (pushedMemory c.cpu 6) (outputMemory c.loopEnd) (spillRegion c.cpu)
    c.save_valid c.saved_byte (savedOffset i) fits
  rw [start]
  change (outputMemory c.loopEnd).readSize .q ((spillRegion c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
  rw [read, c.save_base, ← frame_saved_memory .entry]
  exact frame_saved_word .entry c.cpu i

def returned : Cpu := execute leave c.loopEnd

theorem returns : Returned c.loopEnd c.returned :=
  leave_effect c.loopEnd c.loop_completed.live c.output_separation (c.return_word.symm ▸ c.returnCanonical)

attribute [local irreducible] returned

theorem final_pc : c.returned.rip = c.cpu.mem.readSize .q (returnSlot c.cpu).base :=
  c.returns.link.trans c.return_word

theorem final_stack : c.returned.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
  rw [c.returns.stack, c.loop_stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem final_saved (i : Fin 6) : c.returned.regs.get (savedReg i) = c.cpu.regs.get (savedReg i) :=
  (c.returns.saved i).trans (c.saved_word i)

theorem final_frame (p : Val) (awayStack : ¬(stack c.cpu).Contains p)
    (awayResult : ¬(destination c.cpu).Contains p) : c.returned.mem.read p = c.cpu.mem.read p := by
  rw [c.returns.memory]
  exact (c.output_byte p awayResult).trans (c.loop_byte p awayStack)

theorem result_words : readLimbs c.returned.mem (destination c.cpu).base =
    readLimbs c.loopEnd.mem (resultSlot c.loopEnd).base := by
  rw [c.returns.memory, outputMemory, c.loop_dest, result_slot_base]
  have off (i : Nat) : c.loopEnd.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i) =
      (c.loopEnd.regs.get .rsp + 32#64) + BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [show (fun i => c.loopEnd.mem.readSize .q (c.loopEnd.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i))) =
      (fun i => c.loopEnd.mem.readSize .q ((c.loopEnd.regs.get .rsp + 32#64) + BitVec.ofNat 64 (8 * i))) from
    funext fun i => congrArg (c.loopEnd.mem.readSize .q) (off i)]
  exact copied_limbs _ _ _ _

def expected : NumberBytes :=
  referenceBytes (toLE 32 (initialModulus c.cpu)) (toLE 32 (initialBase c.cpu)) (toLE 32 (initialExp c.cpu))

set_option maxHeartbeats 2900000 in
theorem final_bytes {m : Mem} (same : KeepsBorrowed (scopeAt base c.cpu) c.returned.mem.read m.read) :
    toLE 32 (readLimbs m (destination c.cpu).base).value = c.expected := by
  have words := read_limbs_of_agreement c.returned.mem m (destination c.cpu) c.result.extent (by decide : 32 ≤ 32)
    (fun p h => same p (.inr (.inr h)))
  have mSize : initialModulus c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (constants c.cpu).base).value_lt
  have aSize : initialBase c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (input c.cpu).base).value_lt
  have eSize : initialExp c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  rw [words, c.result_words]
  change toLE 32 (accumulator c.loopEnd) = c.expected
  rw [c.loop_completed.value, c.ready_table_value, c.ready_input_value, c.ready_exponent_value,
    expected, referenceBytes, ofLE_toLE, ofLE_toLE, ofLE_toLE,
    Nat.mod_eq_of_lt mSize, Nat.mod_eq_of_lt aSize, Nat.mod_eq_of_lt eSize]

end Invocation

end Crypto.Secp256k1.ModPow.X86_64
