import Proofs.Keccak256.X86StageGrants

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses returnCode returnSlots popInstruction pop_step release_step
  restoreSlot releaseFrame)
open Crypto.X86_64 (dataAccesses operandAccess)

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

theorem output_word_data (s : Cpu) (n : Nat) (live : s.ms = none) :
    dataTrace (outputWord n) s =
      [⟨false, wordAddress (s.regs.get .rsp) n, 8⟩, ⟨true, wordAddress (s.regs.get .rdi) n, 8⟩] := by
  simp (config := { decide := true }) [outputWord, dataTrace, localAccesses, dataAccesses, operandAccess, load_reg,
    wordAddress, Ea.addr, Ea.offset, Regs.get_set_ne, live]

private theorem copy_output_granted (authority : Authority) (s : Cpu) (live : s.ms = none)
    (apart : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (s.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - s.regs.get .rdi).toNat)
    (read : ReadWords authority (s.regs.get .rsp) 4) (write : WriteWords authority (s.regs.get .rdi) 4)
    (n : Nat) (within : n ≤ 4) : DataGranted authority (copyOutput n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [copyOutput, data_granted_append]
    refine ⟨ih (by omega), (data_granted_iff _ _ _).mpr ?_⟩
    intro a present
    have before := copy_output s live apart n (by omega)
    rw [output_word_data _ _ before.live, before.stack, before.output] at present
    rcases List.mem_cons.mp present with rfl | back
    · exact read n (by omega)
    · have one := List.mem_singleton.mp back
      subst a
      exact write n (by omega)

private def readsUp (stack : Val) : Nat → List DataAccess
  | 0 => []
  | n + 1 => ⟨false, stack, 8⟩ :: readsUp (stack + 8#64) n

private theorem pop_data (cpu : Cpu) (slots : List (GPR × Nat)) (live : cpu.ms = none)
    (ordinary : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    dataTrace (slots.map popInstruction ++ [⟨.ret, 1⟩]) cpu = readsUp (cpu.regs.get .rsp) (slots.length + 1) := by
  induction slots generalizing cpu with
  | nil => rfl
  | cons slot tail ih =>
    let moved := X86.step (popInstruction slot) cpu
    have other := ordinary slot (List.mem_cons_self)
    have frame : moved.regs.get .rsp = cpu.regs.get .rsp + 8#64 := by
      change (X86.step (popInstruction slot) cpu).regs.get .rsp = _
      rw [pop_step _ _ live]
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ other, Regs.get_set_same]
    have moving : moved.ms = none := by
      change (X86.step (popInstruction slot) cpu).ms = none
      rw [pop_step _ _ live]
      exact live
    have next := ih moved moving (fun item member => ordinary item (List.mem_cons_of_mem _ member))
    rw [frame] at next
    exact congrArg (List.cons ⟨false, cpu.regs.get .rsp, 8⟩) next

theorem return_data (s : Cpu) (live : s.ms = none) :
    dataTrace (returnCode 440#64 7) s =
      [⟨false, wordAddress (s.regs.get .rsp) 55, 8⟩, ⟨false, wordAddress (s.regs.get .rsp) 56, 8⟩,
       ⟨false, wordAddress (s.regs.get .rsp) 57, 8⟩, ⟨false, wordAddress (s.regs.get .rsp) 58, 8⟩,
       ⟨false, wordAddress (s.regs.get .rsp) 59, 8⟩, ⟨false, wordAddress (s.regs.get .rsp) 60, 8⟩,
       ⟨false, wordAddress (s.regs.get .rsp) 61, 8⟩] := by
  change dataTrace (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])
    (X86.step ⟨.bin .add .q (.reg .rsp) (.imm 440#64), 7⟩ s) = _
  have ordinary : ∀ slot ∈ returnSlots, slot.1 ≠ .rsp := by decide +kernel
  have released : (releaseFrame s 440#64 7).ms = none := live
  rw [release_step _ _ _ live, pop_data _ _ released ordinary]
  simp only [releaseFrame, Regs.get_set_same, returnSlots, List.length_cons, List.length_nil, readsUp, wordAddress,
    BitVec.add_assoc]
  rfl

private theorem return_granted (authority : Authority) (s : Cpu) (live : s.ms = none)
    (read : ReadWords authority (s.regs.get .rsp) 62) :
    DataGranted authority (returnCode 440#64 7) s := by
  apply (data_granted_iff _ _ _).mpr
  intro a touched
  rw [return_data s live] at touched
  simp only [List.mem_cons, List.not_mem_nil, or_false] at touched
  rcases touched with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply read <;> decide

theorem exit_granted (authority : Authority) (s : Cpu) (live : s.ms = none)
    (apart : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (s.regs.get .rsp) i.val + BitVec.ofNat 64 k.val -
        s.mem.readSize .q (wordAddress (s.regs.get .rsp) 53)).toNat)
    (read : ReadWords authority (s.regs.get .rsp) 62)
    (write : WriteWords authority (s.mem.readSize .q (wordAddress (s.regs.get .rsp) 53)) 4) :
    DataGranted authority exitCode s := by
  let selected := X86.step selectOutput s
  have effect : selected = _ := load_reg s .rdi .rsp 424#64 8 live
  have stack : selected.regs.get .rsp = s.regs.get .rsp := by
    rw [effect]
    simp (config := { decide := true }) [Regs.get_set_ne]
  have dest : selected.regs.get .rdi = s.mem.readSize .q (wordAddress (s.regs.get .rsp) 53) := by rw [effect]; simp [wordAddress]
  have liveSelected : selected.ms = none := by rw [effect]; exact live
  have separated : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (selected.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - selected.regs.get .rdi).toNat := by
    rw [stack, dest]
    exact apart
  have copy := copy_output_granted authority selected liveSelected separated
    (by rw [stack]; exact fun i hi => read i (by omega)) (by rw [dest]; exact write) 4 (by decide)
  let written := runRoundCode (copyOutput 4) selected
  have copied := copy_output selected liveSelected separated 4 (by decide)
  have readSelected : DataGranted authority [selectOutput] s := by
    apply (data_granted_iff _ _ _).mpr
    intro a touched
    have operands : dataTrace [selectOutput] s = [⟨false, wordAddress (s.regs.get .rsp) 53, 8⟩] := by
      simp [selectOutput, dataTrace, localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, wordAddress]
    rw [operands] at touched
    have one := List.mem_singleton.mp touched
    subst a
    exact read 53 (by decide)
  have status : DataGranted authority [success] written := by
    apply (data_granted_iff _ _ _).mpr
    intro a impossible
    exact (List.not_mem_nil impossible).elim
  let out := X86.step success written
  have writtenLive : written.ms = none := copied.live
  have state : out = {written with regs := written.regs.set .rax 0#64, rip := written.rip + 5#64} := by
    change X86.step success written = _
    rw [success, X86.step_mov_reg_imm .d .rax 0#64 writtenLive]
    rfl
  have outLive : out.ms = none := by rw [state]; exact writtenLive
  have outSP : out.regs.get .rsp = s.regs.get .rsp := by
    rw [state]
    simpa (config := { decide := true }) [Regs.get_set_ne] using copied.stack.trans stack
  have ending := return_granted authority out outLive (outSP.symm ▸ read)
  have one (i : Instr) (cpu : Cpu) : runRoundCode [i] cpu = X86.step i cpu := rfl
  simp only [exitCode, outputCode, data_granted_append, run_append, one]
  exact ⟨⟨⟨readSelected, copy⟩, status⟩, ending⟩

end Crypto.Keccak256.X86_64
