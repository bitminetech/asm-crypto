import Proofs.KzgFrPow.X86Output
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.KzgFrMul.X86Access

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64 (byteView savedReg Event)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted restore_grants)
open Crypto.HMACSHA256.X86_64
  (HmacRoutine enteredFrame frame_saved_word savedOffset returnCode returnSlots release_step releaseFrame
    popInstruction restoredState return_run restored_status)
open Crypto.Kzg.FrInverse.X86_64 (execute_return)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def statusZero : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def finishCode : List Instr := statusZero :: returnCode 104#64 4
def cleared (s : Cpu) := step statusZero s
def serial (s : Cpu) := execute (returnCode 104#64 4) (cleared (outputCopied s))
def finishEvents (s : Cpu) := powEvents finishCode (outputCopied s)
def serialEvents (s : Cpu) := throughOutputEvents s ++ finishEvents s

theorem finish_checked : Wrapper.power.checkFragment 0x13a finishCode = true := by decide +kernel

theorem status_effect (s : Cpu) (live : s.ms = none) :
    cleared s =
      { s with
        regs := s.regs.set .rax 0#64
        rip := s.rip + 2#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [cleared, statusZero, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem status_facts (s : Cpu) (live : s.ms = none) :
    (cleared s).ms = none ∧ (cleared s).regs.get .rsp = s.regs.get .rsp ∧
      (cleared s).mem = s.mem ∧ (cleared s).regs.get .rax = 0 := by
  rw [status_effect s live]
  exact ⟨live, Regs.get_set_ne s.regs .rax .rsp 0 (by decide), rfl, Regs.get_set_same s.regs .rax 0⟩

private theorem return_grants {a : Authority} (bottom : Val) (off : Nat) (s : Cpu) (frame : Val)
    (live : s.ms = none) (stack : s.regs.get .rsp + frame = bottom + BitVec.ofNat 64 off)
    (aligned : off % 8 = 0)
    (rights : ∀ j, off ≤ j → j % 8 = 0 → j + 8 ≤ off + 56 →
      DataPermitted a ⟨false, bottom + BitVec.ofNat 64 j, 8⟩) :
    DataGrants a (returnCode frame 4) s := by
  refine ⟨empty_step_grant _ _ _ rfl, ?_⟩
  change DataGrants a (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm frame), 4⟩ s)
  rw [release_step s frame 4 live]
  have atFrame : (releaseFrame s frame 4).regs.get .rsp = bottom + BitVec.ofNat 64 off := by
    simpa only [releaseFrame, Regs.get_set_same] using stack
  exact restore_grants returnSlots bottom off _ live atFrame (by decide) aligned rights

attribute [local irreducible] outputCopied initialized afterBody

theorem Invocation.final_cells {base : Val} (c : Invocation base) (p : Val)
    (noOutput : ¬(outputArea c.cpu).Contains p) (noStack : ¬(totalStack c.cpu).Contains p) :
    (byteView (outputCopied c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
  (c.output_keeps p noOutput (fun h => noStack (c.inside_stack 0 144 (by decide) p h))).trans
    (c.initial_memory p noStack)

theorem Invocation.return_slot {base : Val} (c : Invocation base) :
    (cleared (outputCopied c.cpu)).regs.get .rsp + 104#64 + 48#64 = c.cpu.regs.get .rsp := by
  rw [(status_facts _ c.output_regs.2.2).2.1, c.output_regs.2.1]
  change c.cpu.regs.get .rsp - 200#64 + 48#64 + 104#64 + 48#64 = _
  bv_omega

theorem Invocation.return_link {base : Val} (c : Invocation base) :
    (cleared (outputCopied c.cpu)).mem.readSize .q ((cleared (outputCopied c.cpu)).regs.get .rsp + 104#64 + 48#64) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  rw [c.return_slot, (status_facts _ c.output_regs.2.2).2.2.1]
  have read := read64_in_region (linkedReturn c.cpu) c.returnExtent 0 (by change 8 ≤ 8; decide)
    (m := (outputCopied c.cpu).mem) (n := c.cpu.mem) (fun p h =>
      c.final_cells p (fun hit => c.outputReturn p ⟨hit,h⟩) (fun hit => c.returnSeparate p ⟨hit,h⟩))
  simpa only [linkedReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read

private theorem Invocation.saved_load {base : Val} (c : Invocation base) (i : Fin 6) :
    (cleared (outputCopied c.cpu)).mem.readSize .q
        ((cleared (outputCopied c.cpu)).regs.get .rsp + 104#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      c.cpu.regs.get (savedReg i) := by
  have ptr : (cleared (outputCopied c.cpu)).regs.get .rsp + 104#64 = (powerSaved c.cpu).base := by
    rw [(status_facts _ c.output_regs.2.2).2.1, c.output_regs.2.1]
    change (totalStack c.cpu).base + 48#64 + 104#64 = (totalStack c.cpu).base + 152#64
    rw [BitVec.add_assoc]; rfl
  rw [ptr, (status_facts _ c.output_regs.2.2).2.2.1]
  have keep := read64_in_region (powerSaved c.cpu) (c.slice_valid 152 48 (by decide)) (8 * (5-i.val))
    (by change 8*(5-i.val)+8 ≤ 48; omega)
    (m := (outputCopied c.cpu).mem) (n := (savedPowerFrame c.cpu).mem) (fun p held => by
      have inStack := c.inside_stack 152 48 (by decide) p held
      have farA : ¬(accumulatorSlot c.cpu).Contains p := fun h =>
        c.slice_disjoint 48 32 152 48 (by decide) (by decide) (.inl (by decide)) p ⟨h,held⟩
      have farB : ¬(copySlot c.cpu).Contains p := fun h =>
        c.slice_disjoint 80 32 152 48 (by decide) (by decide) (.inl (by decide)) p ⟨h,held⟩
      have farWork : ¬(innerFrame c.cpu).Contains p := fun h =>
        c.slice_disjoint 0 144 152 48 (by decide) (by decide) (.inl (by decide)) p ⟨h,held⟩
      exact (c.output_keeps p (fun h => c.stackOutput p ⟨inStack,h⟩) farWork).trans
        ((copy32_frame (c.slice_valid 48 32 (by decide)) rfl c.one_copy_memory p farA).trans
          (copy32_frame (c.slice_valid 80 32 (by decide)) rfl c.base_copy_memory p farB)))
  refine keep.trans ?_
  have value := frame_saved_word HmacRoutine.entry c.cpu i
  rw [c.saved_area_base] at value
  exact value

structure SerialResult {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : s.regs.get .rax = 0
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  value : (readLimbs s.mem (outputArea c.cpu).base).value = answer c.cpu
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p

theorem Invocation.finish_result {base : Val} (c : Invocation base) : SerialResult c (serial c.cpu) := by
  let s := cleared (outputCopied c.cpu)
  have clearedFacts := status_facts (outputCopied c.cpu) c.output_regs.2.2
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true := c.return_link.symm ▸ c.returnTarget
  have facts := execute_return s 104#64 clearedFacts.1 can
  have memory : (serial c.cpu).mem = (outputCopied c.cpu).mem := facts.2.2.1.trans clearedFacts.2.2.1
  refine ⟨facts.2.2.2.1, facts.2.1.trans c.return_link, ?_, ?_, fun i => (facts.2.2.2.2 i).trans (c.saved_load i), ?_, ?_⟩
  · change (serial c.cpu).regs.get .rsp = _
    rw [show (serial c.cpu).regs.get .rsp = s.regs.get .rsp + 104#64 + 56#64 from facts.1]
    have addr : s.regs.get .rsp + 104#64 + 48#64 = _ := c.return_slot
    rw [show (56#64 : Val) = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, addr]
  · have ret := return_run s 104#64 4 clearedFacts.1 can
    exact (congrArg (fun t : Cpu => t.regs.get .rax) ret).trans
      ((restored_status s 104#64 4).trans clearedFacts.2.2.2)
  · rw [memory]; exact c.output_value
  · intro p stack res
    rw [memory]; exact c.final_cells p res stack

theorem Invocation.finish_trace {base : Val} (c : Invocation base) :
    LinkedReplay base c.borrowed.authority (outputCopied c.cpu) (finishEvents c.cpu) (serial c.cpu) := by
  let u := outputCopied c.cpu
  let a := c.borrowed.authority
  have clear := status_facts u c.output_regs.2.2
  have sp : (cleared u).regs.get .rsp + 104#64 = (totalStack c.cpu).base + 152#64 := by
    rw [clear.2.1, c.output_regs.2.1]
    change (totalStack c.cpu).base + 48#64 + 104#64 = _
    rw [BitVec.add_assoc]; rfl
  have restore : DataGrants a (returnCode 104#64 4) (cleared u) := by
    apply return_grants (totalStack c.cpu).base 152 _ 104#64 clear.1 sp (by decide)
    intro j lo aligned hi
    by_cases saved : j + 8 ≤ 200
    · exact c.borrowed.stack_grant false j 8 saved
    · have endSlot : j = 200 := by omega
      subst j
      have addr := c.setup_pointers.entrySP
      change DataPermitted a ⟨false, (totalStack c.cpu).base + 200#64, 8⟩
      rw [← addr]
      simpa only [linkedReturn, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        region_data a (linkedReturn c.cpu) c.returnExtent false c.borrowed.returnRead 0 8 (by change 8 ≤ 8; decide)
  have grants : DataGrants a finishCode u := ⟨empty_step_grant _ _ _ rfl, restore⟩
  have code := c.through_output.keeps_code c.power_authority (c.code .power)
  exact fragment_replay finish_checked c.output_regs.1 code c.power_authority
    (scalar_grants (by decide +kernel) grants) c.finish_result.live

theorem Invocation.serial_trace {base : Val} (c : Invocation base) :
    LinkedReplay base c.borrowed.authority c.cpu (serialEvents c.cpu) (serial c.cpu) :=
  c.through_output.append c.finish_trace

end Crypto.Kzg.FrPow.X86_64
