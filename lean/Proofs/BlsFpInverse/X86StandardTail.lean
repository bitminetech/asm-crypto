import Proofs.BlsFpInverse.X86StandardPowered
import Proofs.BlsFpSqrt.X86Return

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction releaseFrame release_step
  restoredState restored_stack_and_link restored_register restored_live savedOffset frame_saved_word frame_saved_memory pushedMemory)
open Crypto.BlsFpSqrt.X86_64 (reported report setStatus)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def finish : List Instr := setStatus 0 :: returnCode 8#64 4

def finalState (s : Cpu) : Cpu := restoredState (reported s 0) 8#64 4

theorem finish_span : checkedFragment fast 35 finish = true := by first | decide +kernel | cases fast <;> decide +kernel

theorem return_input {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : Powered c s) :
    s.mem.readSize .q (s.regs.get .rsp + 56#64) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  rw [ready.stack, BitVec.sub_add_cancel]
  have same := read_word_of_agreement c.cpu.mem s.mem (returnArea c.cpu) c.returnSlot.extent
    (fun p inSlot => ready.unchanged p
      (fun owns => c.exclusiveShared p (.inl owns) (.inr (.inr (.inr (.inr inSlot)))))
      (fun owns => c.exclusiveShared p (.inr owns) (.inr (.inr (.inr (.inr inSlot))))))
    0 (by change 0 + 8 ≤ 8; decide)
  simpa only [returnArea, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using same

theorem finish_effect {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu}
    (ready : Powered c s) : execute finish s = finalState s := by
  have target : canonical ((reported s 0).mem.readSize .q ((reported s 0).regs.get .rsp + 8#64 + 48#64)) = true := by
    simp only [reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), BitVec.add_assoc]
    change canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true
    rw [return_input ready]
    exact c.canonicalReturn
  change execute (returnCode 8#64 4) (step (setStatus 0) s) = _
  rw [report _ _ ready.live]
  exact caller_leave_execution _ _ _ ready.live target

private theorem finish_data {fast : Bool} {base : Val} (c : Invocation fast base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    Crypto.Poly1305.X86_64.DataGrants c.authority (finish) s := by
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [report _ _ live]
  have active : (reported s 0).ms = none := live
  have sp : (reported s 0).regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    unfold reported
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), stack]
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change Crypto.Poly1305.X86_64.DataGrants c.authority (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ (reported s 0))
  rw [release_step _ _ _ active]
  have moved : (releaseFrame (reported s 0) 8#64 4).regs.get .rsp =
      (frame c.cpu).base + BitVec.ofNat 64 952 := by
    rw [releaseFrame, Regs.get_set_same, sp]
    change c.cpu.regs.get .rsp - 56#64 + 8#64 = c.cpu.regs.get .rsp - 1000#64 + 952#64
    bv_omega
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by first | decide +kernel | cases fast <;> decide +kernel
  apply restore_grants returnSlots (frame c.cpu).base 952 (releaseFrame (reported s 0) 8#64 4) (by exact active) moved safe (by decide)
  intro j low align high
  by_cases inFrame : j + 8 ≤ 1000
  · exact Crypto.BlsFpPow.X86_64.word_access _ _ false _ c.frame_valid inFrame c.stackRead
  · have max := high
    change j + 8 ≤ 952 + (returnSlots.length + 1) * 8 at max
    have count : returnSlots.length = 6 := by first | decide +kernel | cases fast <;> decide +kernel
    have aligned : j % 8 = 0 := align
    have last : j = 1000 := by omega
    subst j
    have addr : (frame c.cpu).base + BitVec.ofNat 64 1000 = (returnArea c.cpu).base := by
      change c.cpu.regs.get .rsp - 1000#64 + 1000#64 = _
      rw [BitVec.sub_add_cancel]
      rfl
    rw [addr]
    have allowed := Crypto.BlsFpPow.X86_64.word_access _ _ false 0 c.returnSlot.extent
      (by change 0 + 8 ≤ 8; decide) c.returnSlot.read
    simpa using allowed

theorem tail_replay {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : Powered c s)
    (image : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s) :
    WrapperReplay fast base c.authority s (publicEvents finish s) (finalState s) := by
  have alive : (execute finish s).ms = none := by
    rw [finish_effect ready, finalState, restored_live]
    exact ready.live
  have reached := replay_fragment_events finish_span ready.pc image (c.codeRights .inverse)
    (finish_data c s ready.live ready.stack) alive
  rw [finish_effect ready] at reached
  exact reached

theorem saved_address (s : Cpu) : (savedArea s).base = Crypto.HMACSHA256.X86_64.savedBase s := by
  change s.regs.get .rsp - 1000#64 + 952#64 = s.regs.get .rsp - 48#64
  bv_omega

private theorem result_saved {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu}
    (ready : Powered c s) (i : Fin 6) :
    (finalState s).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  have ptr : (reported s 0).regs.get .rsp + 8#64 = (savedArea c.cpu).base := by
    rw [reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), ready.stack, saved_address]
    change c.cpu.regs.get .rsp - 56#64 + 8#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have valid := regionSlice_valid (frame c.cpu) 952 48 c.frame_valid (by change 952 + 48 ≤ 1000; decide)
  have same := read_word_of_agreement _ _ _ valid ready.saved (savedOffset i)
    (by change 8 * (5 - i.val) + 8 ≤ 48; have := i.isLt; omega)
  have old := frame_saved_word .entry c.cpu i
  rw [frame_saved_memory] at old
  change (restoredState (reported s 0) 8#64 4).regs.get (savedReg i) = _
  rw [restored_register, ptr]
  change s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
  change s.mem.readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _ at same
  rw [same]
  change (pushedMemory c.cpu 6).readSize .q ((savedArea c.cpu).base + BitVec.ofNat 64 (savedOffset i)) = _
  rw [saved_address]
  exact old

structure SerialResult {fast : Bool} {base : Val} (c : Invocation fast base) (out : Cpu) : Prop where
  value : (readLimbs out.mem (outputArea c.cpu).base).value = inverseValue c.cpu
  code : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  preserved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

theorem serial_result {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu}
    (ready : Powered c s) : SerialResult c (finalState s) := by
  have restored := restored_stack_and_link (reported s 0) 8#64 4
  refine ⟨?_, ?_, ?_, ?_, result_saved ready, ?_, (restored_live _ _ _).trans ready.live⟩
  · rw [finalState, restored.2.2]
    exact ready.value
  · have rax (x : Cpu) : (restoredState x 8#64 4).regs.get .rax = x.regs.get .rax := by
      simp (config := {decide := true}) [restoredState, Crypto.HMACSHA256.X86_64.readyReturn,
        returnSlots, Crypto.HMACSHA256.X86_64.restoreSlot, releaseFrame, Regs.get_set_ne]
    rw [finalState, rax, reported, Regs.get_set_same]
    simp [Value.writeView, Value.trunc, Size.mask]
  · rw [finalState, restored.2.1]
    change s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64) = _
    rw [BitVec.add_assoc]
    exact return_input ready
  · rw [finalState, restored.1]
    change s.regs.get .rsp + 8#64 + 56#64 = _
    rw [ready.stack]
    bv_omega
  · rw [finalState, restored.2.2]
    exact ready.unchanged

end Crypto.BlsFpInverse.X86_64.Standard
