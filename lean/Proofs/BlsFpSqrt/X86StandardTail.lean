import Proofs.BlsFpSqrt.X86StandardDecisionReplay
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16384
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append lea_word_effect DataPermitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction releaseFrame release_step restored_stack_and_link restored_register restoredState restored_live savedOffset frame_saved_word frame_saved_memory pushedMemory)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse.X86_64 (copy_grants)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)
open Crypto.BlsG1Neg.X86_64 (copySequence copied_words_memory)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)
open Crypto.BlsFpSqrt.X86_64 (chosen Decided copied copySetup copy_result reported finish report run_finish)
structure AtTail {fast : Bool} {base : Val} (c : Invocation fast base) (s : Cpu) : Prop where
  pc : s.rip = base + (if accepted c.cpu then 175#64 else 286#64)
  stack : s.regs.get .rsp = (candidateArea c.cpu).base
  destination : s.regs.get .rbx = (outputArea c.cpu).base
  live : s.ms = none
  value : (readLimbs s.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p
  frame : ∀ p, ¬(frame c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p

theorem ready_tail {fast : Bool} {base : Val} {c : Invocation fast base} {t : Cpu}
    (sq : Squared c t) (decision : Decided t (chosen t)) : AtTail c (chosen t) := by
  refine ⟨?_, ?_, decision.destination.trans sq.savedOutput, decision.live, ?_, ?_, ?_⟩
  · rw [decision.pc, sq.pc, decision_value sq]
    cases accepted c.cpu <;> simp [BitVec.add_assoc]
  · rw [decision.stack, sq.stack, candidate_address]
  · rw [decision.memory]; exact sq.candidate
  · intro p region
    rw [decision.memory]
    exact sq.saved p region
  · intro p away
    rw [decision.memory]
    exact sq.unchanged p away

theorem saved_address (s : Cpu) : (savedArea s).base = Crypto.HMACSHA256.X86_64.savedBase s := by
  change s.regs.get .rsp - 1096#64 + 1048#64 = s.regs.get .rsp - 48#64
  bv_omega

private theorem copy_pointers (s : Cpu) (live : s.ms = none) :
    (execute copySetup s).regs.get .rcx = s.regs.get .rsp ∧
    (execute copySetup s).regs.get .rdx = s.regs.get .rbx ∧ (execute copySetup s).ms = none := by
  simp only [copySetup, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [live, Regs.get_set_ne]

private theorem copy_stack {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) :
    (copied s).regs.get .rsp = (candidateArea c.cpu).base :=
  ((copy_result s ready.live).saved .rsp (by decide) (by decide) (by decide)).trans ready.stack

private theorem success_data {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s)
    (success : accepted c.cpu = true) : DataGrants c.authority (copySetup ++ copySequence 6) s := by
  rw [data_grants_append]
  have pointers := copy_pointers s ready.live
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, copy_grants 6 _ pointers.2.2 ?_ ?_⟩
  · intro n inside
    rw [pointers.1, ready.stack]
    exact Crypto.BlsFpPow.X86_64.word_access _ _ false _
      (regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide))
      (by change 8 * n + 8 ≤ 48; omega)
      (fun p h => c.stackRead p (regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) p h))
  · intro n inside
    rw [pointers.2.1, ready.destination]
    exact Crypto.BlsFpPow.X86_64.word_access _ _ true _ c.outputValid
      (by change 8 * n + 8 ≤ 48; omega) (fun p h => c.outputWrite p h)

private theorem finish_data {fast : Bool} {base : Val} (c : Invocation fast base) (s : Cpu) (n : Val) (live : s.ms = none)
    (stack : s.regs.get .rsp = (candidateArea c.cpu).base) :
    DataGrants c.authority (finish n) s := by
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [report _ _ live]
  have active : (reported s n).ms = none := live
  have sp : (reported s n).regs.get .rsp = (candidateArea c.cpu).base := by
    unfold reported
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), stack]
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change DataGrants c.authority (returnSlots.map popInstruction ++ [returnInstr])
    (step ⟨.bin .add .q (.reg .rsp) (.imm 104#64), 4⟩ (reported s n))
  rw [release_step _ _ _ active]
  have moved : (releaseFrame (reported s n) 104#64 4).regs.get .rsp =
      (frame c.cpu).base + BitVec.ofNat 64 1048 := by
    rw [releaseFrame, Regs.get_set_same, sp]
    change ((frame c.cpu).base + 944#64 + 104#64) = _
    rw [BitVec.add_assoc]; rfl
  have safe : ∀ r ∈ returnSlots, r.1 ≠ GPR.rsp := by decide +kernel
  apply restore_grants returnSlots (frame c.cpu).base 1048 (releaseFrame (reported s n) 104#64 4) (by exact active) moved safe (by decide)
  intro j low align high
  by_cases inFrame : j + 8 ≤ 1096
  · exact Crypto.BlsFpPow.X86_64.word_access _ _ false _ c.frame_valid inFrame c.stackRead
  · have max := high
    change j + 8 ≤ 1048 + (returnSlots.length + 1) * 8 at max
    have count : returnSlots.length = 6 := by decide +kernel
    have aligned : j % 8 = 0 := align
    have last : j = 1096 := by omega
    subst j
    have addr : (frame c.cpu).base + BitVec.ofNat 64 1096 = (returnArea c.cpu).base := by
      change c.cpu.regs.get .rsp - 1096#64 + 1096#64 = _
      rw [BitVec.sub_add_cancel]
      rfl
    rw [addr]
    have allowed := Crypto.BlsFpPow.X86_64.word_access _ _ false 0 c.returnSlot.extent
      (by change 0 + 8 ≤ 8; decide) c.returnSlot.read
    simpa using allowed

theorem copied_memory {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) :
    byteView (copied s).mem = writeWords (byteView s.mem) (outputArea c.cpu).base
      (fun i => (byteView s.mem).read64 ((candidateArea c.cpu).base + BitVec.ofNat 64 (8 * i))) 6 := by
  rw [(copy_result s ready.live).mem, ready.stack, ready.destination]
  apply copied_words_memory
  · exact regionSlice_valid _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide)
  · exact c.outputValid
  · intro p h
    exact c.stackOutput p ⟨regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) p h.1, h.2⟩

theorem copy_outside {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s)
    (p : Val) (outside : ¬(outputArea c.cpu).Contains p) : (copied s).mem.read p = s.mem.read p := by
  have same := writeWords_outside (byteView s.mem) (outputArea c.cpu).base
    (fun i => (byteView s.mem).read64 ((candidateArea c.cpu).base + BitVec.ofNat 64 (8 * i))) 6 p
    (caller_outside_delta _ c.outputValid p outside)
  rw [← copied_memory ready] at same
  simpa only [byteView_read] using read8_of_cell p same

def finalSource (s : Cpu) (ok : Bool) : Cpu := if ok then copied s else s

def finalState (s : Cpu) (ok : Bool) : Cpu :=
  restoredState (reported (finalSource s ok) (if ok then 0 else 10)) 104#64 4

theorem final_input_stack {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool) :
    (finalSource s ok).regs.get .rsp = (candidateArea c.cpu).base := by
  cases ok
  · simpa only [finalSource, Bool.false_eq_true, if_false] using ready.stack
  · simpa only [finalSource, if_true] using copy_stack ready

theorem final_input_live {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool) :
    (finalSource s ok).ms = none := by
  cases ok
  · simpa only [finalSource, Bool.false_eq_true, if_false] using ready.live
  · simpa only [finalSource, if_true] using (copy_result s ready.live).live

theorem return_input {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s) (ok : Bool) :
    (finalSource s ok).mem.readSize .q ((finalSource s ok).regs.get .rsp + 152#64) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  have ptr : (finalSource s ok).regs.get .rsp + 152#64 = c.cpu.regs.get .rsp := by
    rw [final_input_stack ready ok, candidate_address, BitVec.sub_add_cancel]
  rw [ptr]
  have old : ∀ p, (returnArea c.cpu).Contains p → (finalSource s ok).mem.read p = c.cpu.mem.read p := by
    intro p h
    have outside : ¬(frame c.cpu).Contains p := fun owns =>
      c.exclusiveShared p (.inl owns) (.inr (.inr (.inr (.inr h))))
    have noOutput : ¬(outputArea c.cpu).Contains p := fun owns =>
      c.exclusiveShared p (.inr owns) (.inr (.inr (.inr (.inr h))))
    cases ok
    · exact ready.frame p outside
    · exact (copy_outside ready p noOutput).trans (ready.frame p outside)
  have same := read_word_of_agreement _ _ (returnArea c.cpu) c.returnSlot.extent old 0
    (by change 0 + 8 ≤ 8; decide)
  simpa only [returnArea, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same

def tailProgram (ok : Bool) : List Instr :=
  if ok then (copySetup ++ copySequence 6) ++ finish 0 else finish 10

theorem tail_exact {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s)
    (code : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s) :
    WrapperReplay fast base c.authority s
      (Crypto.X25519.Mul.X86_64.publicEvents (tailProgram (accepted c.cpu)) s)
      (finalState s (accepted c.cpu)) := by
  have target (ok : Bool) : canonical
      ((finalSource s ok).mem.readSize .q ((finalSource s ok).regs.get .rsp + 152#64)) = true := by
    rw [return_input ready ok]
    exact c.canonicalReturn
  have run (ok : Bool) : execute (finish (if ok then 0 else 10)) (finalSource s ok) = finalState s ok :=
    run_finish _ _ (final_input_live ready ok) (target ok)
  have alive (ok : Bool) : (finalState s ok).ms = none := by
    unfold finalState
    rw [restored_live]
    exact final_input_live ready ok
  cases ok : accepted c.cpu
  · have pc : s.rip = base + BitVec.ofNat 64 286 := by simpa [ok] using ready.pc
    have out : execute (finish 10) s = finalState s false := run false
    have walked := replay_fragment_events (spans_checked fast).2.2.2.2 pc code (c.codeRights .sqrt)
      (finish_data c s 10 ready.live ready.stack) (out.symm ▸ alive false)
    exact out ▸ walked
  · have pc : s.rip = base + BitVec.ofNat 64 175 := by simpa [ok] using ready.pc
    have effect : execute ((copySetup ++ copySequence 6) ++ finish 0) s = finalState s true := by
      rw [execute_append]
      exact run true
    have data := (data_grants_append _ _ _ _).mpr
      ⟨success_data ready ok, finish_data c (copied s) 0 (final_input_live ready true) (copy_stack ready)⟩
    have walked := replay_fragment_events (spans_checked fast).2.2.2.1 pc code (c.codeRights .sqrt)
      data (effect.symm ▸ alive true)
    exact effect ▸ walked

theorem tail_replay {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} (ready : AtTail c s)
    (code : Crypto.X86_64.FieldReplay.loaded (instructions fast) base s) :
    ∃ events, WrapperReplay fast base c.authority s events (finalState s (accepted c.cpu)) :=
  ⟨_, tail_exact ready code⟩

end Crypto.BlsFpSqrt.X86_64.Standard
