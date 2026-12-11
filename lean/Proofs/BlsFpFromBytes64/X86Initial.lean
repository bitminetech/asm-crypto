import Proofs.BlsFpFromBytes64.X86Invocation
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside savedBase)

def initialized (s : Cpu) : Cpu := execute loadInput (captured s)

structure Initialized (s t : Cpu) : Prop where
  memory : byteView t.mem = encodedLocals (byteView (captured s).mem)
    (input s).base (s.regs.get .rsp - 200#64) 12
  stack : t.regs.get .rsp = s.regs.get .rsp - 200#64
  destination : t.regs.get .rbx = (output s).base
  pc : t.rip = s.rip + 149#64
  live : t.ms = s.ms

theorem local_area_base (s : Cpu) : (localArea s).base = s.regs.get .rsp - 200#64 := by
  rw [localArea, stack, stackRegion_slice _ _ _ _ (by decide)]

theorem saved_address (s : Cpu) : (saved s).base = savedBase s := by
  rw [saved, stack, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem captured_mem_outside {base : Val} (c : Invocation profile base) (p : Val) (outside : ¬(stack c.cpu).Contains p) :
    (captured c.cpu).mem.read p = c.cpu.mem.read p := by
  have valid : (saved c.cpu).Valid := regionSlice_valid _ _ _ c.stackValid (by change _ ≤ 264; decide)
  have inStack := regionSlice_inside (stack c.cpu) 216 48 c.stackValid (by change _ ≤ 264; decide) p
  have separated := caller_outside_delta _ valid p (fun h => outside (inStack h))
  rw [saved_address] at separated
  exact frame_saved_outside .entry c.cpu p separated

theorem captured_input {base : Val} (c : Invocation profile base) :
    inputAt (byteView (captured c.cpu).mem) (input c.cpu).base =
      inputAt (byteView c.cpu.mem) (input c.cpu).base := by
  apply inputs_agree
  intro i inside
  simp only [byteView_read]
  apply captured_mem_outside c
  intro stackHit
  exact c.stackInput _ ⟨stackHit, caller_region_contains_offset _ c.inputValid _ inside⟩

theorem load_window {base : Val} (c : Invocation profile base) : LoadWindow (captured c.cpu) := by
  constructor
  · simpa only [captured_source] using c.inputValid
  · rw [captured_stack]
    have h := regionSlice_valid (stack c.cpu) 64 96 c.stackValid (by change _ ≤ 264; decide)
    rw [stack, stackRegion_slice _ _ _ _ (by decide)] at h
    exact h
  · rw [captured_stack, captured_source]
    apply disjoint_subsets c.stackInput (c := ⟨c.cpu.regs.get .rsp - 200#64, 96⟩)
    · have h := regionSlice_inside (stack c.cpu) 64 96 c.stackValid (by change _ ≤ 264; decide)
      rw [stack, stackRegion_slice _ _ _ _ (by decide)] at h
      exact h
    · exact fun _ h => h

theorem limb_pc (s : Cpu) : (operandsAfter s 8).rip = s.rip + 94#64 := by
  simp only [operandsAfter, List.range_succ, List.range_zero, List.nil_append, List.foldl_append,
    List.foldl_cons, List.foldl_nil, stagedLimb, stagedWord, BitVec.add_assoc]
  rfl

attribute [local irreducible] execute operandsAfter in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem initialized_facts {base : Val} (c : Invocation profile base) : Initialized c.cpu (initialized c.cpu) := by
  let s := captured c.cpu
  let loaded := operandsAfter s 8
  have live : s.ms = none := c.live
  have loadedLive := (operands_live s 8).trans live
  have cleared := clear_effect loaded loadedLive
  rw [initialized, operands_body s live]
  refine ⟨?_, cleared.stack.trans ((operands_stack s 8).trans (captured_stack c.cpu)),
    cleared.destination.trans ((operands_destination s 8).trans (captured_destination c.cpu)), ?_,
    cleared.live.trans (loadedLive.trans c.live.symm)⟩
  · rw [cleared.mem, zeroedMemory]
    simp only [byteView_write64]
    rw [show byteView loaded.mem = _ from operand_memory s (load_window c) 8 (by decide)]
    rw [show loaded.regs.get .rsp = _ from operands_stack s 8, captured_stack, captured_source]
    rfl
  · rw [cleared.pc, limb_pc, captured_pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.BlsFpFromBytes64.X86_64
