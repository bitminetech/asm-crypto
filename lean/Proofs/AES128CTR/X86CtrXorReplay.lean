import Proofs.AES128CTR.X86CtrIterationReplay
import Proofs.AES128CTR.X86CtrXorLeaf

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (AES128Schedule CTRIncrement)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter execute_append caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (returnCode)

def ctrXorSetupCode : List Instr := callerEnter 72#64 4 ++ ctrXorArguments ++ loadCounterCode

set_option maxRecDepth 8192 in
theorem ctr_xor_fragments_checked :
    checkFragment .xor 0 ctrXorSetupCode = true ∧
    checkFragment .xor 0xd9 (returnCode 72#64 4) = true := by
  decide +kernel

private theorem ctr_xor_setup_code (s : Cpu) : execute ctrXorSetupCode s = ctrXorStart s := by
  simp only [ctrXorSetupCode, ctrXorStart, ctrXorPrepared, ctrXorEnter, execute, List.foldl_append]

def ctrBatchesEvents (s : Cpu) (mode : CTRIncrement) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => ctrBatchesEvents s mode n ++ ctrIterationEvents (runCtrBatches s mode n) mode

def ctrXorEvents (s : Cpu) (mode : CTRIncrement) : List Crypto.X86_64.Event :=
  let start := ctrXorStart s
  ((observations ctrXorSetupCode s ++ ctrBatchesEvents start mode (ctrBatches start)) ++
    observations ctrEmptyCheck (runCtrBatches start mode (ctrBatches start))) ++
    observations (returnCode 72#64 4) (ctrXorBody s mode)

set_option maxRecDepth 8192 in
theorem ctr_batches_observed (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (n cipherBudget : Nat)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c)
    (marker : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (access : ∀ i < n, CtrIterationReplayAccess base a (runCtrBatches s mode i) mode)
    (cipher : ∀ i < n, CtrIterationCipher base a (runCtrBatches s mode i) mode cipherBudget)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (ctrBatchesEvents s mode n) (runCtrBatches s mode n) ∧
      (ctrBatchesEvents s mode n).length ≤ (229 + cipherBudget) * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let prior := runCtrBatches s mode n
    have earlier (i : Nat) (inside : i < n) := access i (by omega)
    obtain ⟨front, headSize⟩ := ih earlier (fun i h => cipher i (by omega))
    have grants := access n (by omega)
    have progress := ctr_batches_effect base s mode n live pc marker (fun i h => (earlier i h).execute)
    obtain ⟨back, tailSize⟩ := ctr_iteration_observed base a prior mode cipherBudget progress.live progress.pc grants
      (front.keeps_code entry code) entry (cipher n (by omega))
    refine ⟨front.append back, ?_⟩
    change (ctrIterationEvents (runCtrBatches s mode n) mode).length ≤ _ at tailSize
    rw [ctrBatchesEvents, List.length_append, Nat.mul_succ]
    omega

structure CtrXorReplayAccess (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) : Prop where
  helper : CtrXorLeafAccess base s mode schedule
  setup : DataGrants a ctrXorSetupCode s
  iteration : ∀ i < ctrBatches (ctrXorStart s), CtrIterationReplayAccess base a (runCtrBatches (ctrXorStart s) mode i) mode
  leave : DataGrants a (returnCode 72#64 4) (ctrXorBody s mode)

attribute [local irreducible] ctrXorStart ctrXorBody runCtrBatches

set_option maxRecDepth 8192 in
theorem ctr_xor_observed (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (input : ByteArray) (cipherBudget : Nat) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (modeArg : s.regs.get .r9 = ctrModeWord mode) (len : input.size = (s.regs.get .r8).toNat)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read (atByte (s.regs.get .rdx) i) = input[i].toBitVec)
    (access : CtrXorReplayAccess base a s mode schedule) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a)
    (cipher : ∀ i < ctrBatches (ctrXorStart s), CtrIterationCipher base a (runCtrBatches (ctrXorStart s) mode i) mode cipherBudget) :
    CtrNativeRun base a s (ctrXorEvents s mode) (executeCtrXor s mode) ∧
      (ctrXorEvents s mode).length ≤ 26 + (229 + cipherBudget) * ctrBatches (ctrXorStart s) := by
  let start := ctrXorStart s
  let finished := runCtrBatches start mode (ctrBatches start)
  let returned := ctrXorBody s mode
  have initialized := ctr_xor_entry_effect base s live pc access.helper.counter
  have ready : (execute ctrXorSetupCode s).ms = none := by rw [ctr_xor_setup_code]; exact initialized.live
  have opened := fragment_observed ctr_xor_fragments_checked.1
    (pc.trans (xor_at base _)) code entry access.setup ready
  rw [ctr_xor_setup_code] at opened
  obtain ⟨ran, batchSize⟩ := ctr_batches_observed base a start mode (ctrBatches start) cipherBudget
    initialized.live initialized.pc (initialized.mode.trans modeArg) access.iteration cipher (opened.keeps_code entry code) entry
  have through := opened.append ran
  have progress := ctr_batches_effect base start mode (ctrBatches start) initialized.live initialized.pc
    (initialized.mode.trans modeArg) access.helper.iterations.iteration
  have exit := ctr_loop_exhausted base start mode initialized.live initialized.pc (initialized.mode.trans modeArg)
    access.helper.iterations.iteration access.helper.exit
  have guardData : DataGrants a ctrEmptyCheck finished := ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have checked := fragment_observed ctr_iteration_fragments_checked.1
    (progress.pc.trans (xor_at base _)) (through.keeps_code entry code) entry guardData exit.2.2.2.1
  have guardRun : CtrNativeRun base a finished (observations ctrEmptyCheck finished) returned := by simpa only [returned, ctrXorBody, ctrXorBeforeReturn, start] using checked
  have before := through.append guardRun
  have result := ctr_xor_leaf_effect base s mode schedule input live pc link modeArg len encoded access.helper
  have returnPC : returned.rip = ctrXorPC base 0xd9 := by
    simpa only [returned, ctrXorBody, start] using exit.2.2.2.2
  have returning : (execute (returnCode 72#64 4) returned).ms = none := by
    simpa only [returned, executeCtrXor] using result.2.2.2.1
  have ended := fragment_observed ctr_xor_fragments_checked.2
    (returnPC.trans (xor_at base _)) (before.keeps_code entry code) entry access.leave returning
  have saved : CtrNativeRun base a returned (observations (returnCode 72#64 4) returned) (executeCtrXor s mode) := by
    simpa only [returned, executeCtrXor] using ended
  refine ⟨before.append saved, ?_⟩
  simp only [ctrXorEvents, List.length_append, observations_length,
    show ctrXorSetupCode.length = 16 from rfl, show ctrEmptyCheck.length = 2 from rfl,
    show (returnCode 72#64 4).length = 8 from rfl]
  dsimp only [start] at batchSize
  omega

theorem ctr_xor_native (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (input : ByteArray) (cipherBudget : Nat) (live : s.ms = none) (pc : s.rip = ctrXorPC base 0)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (modeArg : s.regs.get .r9 = ctrModeWord mode) (len : input.size = (s.regs.get .r8).toNat)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read (atByte (s.regs.get .rdx) i) = input[i].toBitVec)
    (access : CtrXorReplayAccess base a s mode schedule) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a)
    (cipher : ∀ i < ctrBatches (ctrXorStart s), CtrIterationCipher base a (runCtrBatches (ctrXorStart s) mode i) mode cipherBudget) :
    ∃ events, CtrNativeRun base a s events (executeCtrXor s mode) ∧
      events.length ≤ 26 + (229 + cipherBudget) * ctrBatches (ctrXorStart s) :=
  ⟨_, ctr_xor_observed base a s mode schedule input cipherBudget live pc link modeArg len encoded access code entry cipher⟩

def ctrXorPublicRegisters : List GPR := [.rsp, .rdi, .rsi, .rdx, .rcx, .r8, .r9]

private theorem xor_setup_public {s t : Cpu} (same : PublicRegisters ctrXorPublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations ctrXorSetupCode s = observations ctrXorSetupCode t := by
  let savedS := ctrXorEnter s
  let savedT := ctrXorEnter t
  have sp := same.values .rsp (by simp [ctrXorPublicRegisters])
  have counter := same.values .rsi (by simp [ctrXorPublicRegisters])
  have enter := caller_enter_public 72#64 4 same.pc sp liveS liveT
  have formulaS : savedS = _ := caller_enter_execution s 72#64 4 liveS
  have formulaT : savedT = _ := caller_enter_execution t 72#64 4 liveT
  obtain ⟨liveOpenedS, cursorS, regsS, _⟩ := entered_caller_state s 72#64 4
  obtain ⟨liveOpenedT, cursorT, regsT, _⟩ := entered_caller_state t 72#64 4
  have activeS : savedS.ms = none := (congrArg Cpu.ms formulaS).trans (liveOpenedS.trans liveS)
  have activeT : savedT.ms = none := (congrArg Cpu.ms formulaT).trans (liveOpenedT.trans liveT)
  have state : PublicRegisters [.rsp, .rsi] savedS savedT := by
    refine ⟨by rw [formulaS, formulaT, cursorS, cursorT, same.pc], ?_⟩
    intro r member
    rw [formulaS, formulaT, regsS, regsT]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp only [Regs.get_set_same, Crypto.Poly1305.X86_64.callerStack, sp]
    · simp only [Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ GPR.rsi), counter]
  have argsS := (ctr_xor_arguments_effect savedS activeS).2.2.2
  have argsT := (ctr_xor_arguments_effect savedT activeT).2.2.2
  obtain ⟨args, ready⟩ := public_fragment (ops := ctrXorArguments) state (by decide +kernel) argsS argsT
  have loadsS := (load_counter_effect (ctrXorPrepared s) argsS).2.2.2.1
  have loadsT := (load_counter_effect (ctrXorPrepared t) argsT).2.2.2.1
  have loads := (public_fragment (ops := loadCounterCode) ready (by decide +kernel) loadsS loadsT).1
  have shape : ctrXorSetupCode = (callerEnter 72#64 4 ++ ctrXorArguments) ++ loadCounterCode := by
    simp only [ctrXorSetupCode, List.append_assoc]
  simp only [shape, observations_append, execute_append]
  exact congrArg₂ List.append (congrArg₂ List.append enter args) loads

private theorem ctr_batch_public_state (base : Val) (mode : CTRIncrement) (n : Nat) {s t u v : Cpu}
    (same : PublicRegisters ctrLoopPublicRegisters s t)
    (left : CtrBatchProgress base s u mode n) (right : CtrBatchProgress base t v mode n) :
    PublicRegisters ctrLoopPublicRegisters u v := by
  have count := same.values .r13 (by simp [ctrLoopPublicRegisters])
  have completed : ctrCompleted s n = ctrCompleted t n := by unfold ctrCompleted ctrRemaining; rw [count]
  refine ⟨left.pc.trans right.pc.symm, ?_⟩
  intro r member
  have value := same.values r member
  simp only [ctrLoopPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact left.stack.trans (value.trans right.stack.symm)
  · exact left.schedule.trans (value.trans right.schedule.symm)
  · change copySource u = copySource v
    rw [left.source, right.source, completed, copySource, copySource, value]
  · change copyTarget u = copyTarget v
    rw [left.target, right.target, completed, copyTarget, copyTarget, value]
  · apply BitVec.eq_of_toNat_eq
    change ctrRemaining u = ctrRemaining v
    rw [left.count, right.count, ctrRemaining, ctrRemaining, count]

private theorem ctr_batches_public (base : Val) (mode : CTRIncrement) (n : Nat) {s t : Cpu}
    (same : PublicRegisters ctrLoopPublicRegisters s t) (pc : s.rip = ctrXorPC base 0x2c)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (modeS : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (modeT : t.mem.readSize .q (ctrModeAddress t) = ctrModeWord mode)
    (a : ∀ i < n, CtrIterationAccess base (runCtrBatches s mode i) mode)
    (b : ∀ i < n, CtrIterationAccess base (runCtrBatches t mode i) mode) :
    ctrBatchesEvents s mode n = ctrBatchesEvents t mode n := by
  have pcT := same.pc.symm.trans pc
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlyS (i : Nat) (within : i < n) := a i (by omega)
    have earlyT (i : Nat) (within : i < n) := b i (by omega)
    have left := ctr_batches_effect base s mode n liveS pc modeS earlyS
    have right := ctr_batches_effect base t mode n liveT pcT modeT earlyT
    have step := ctr_iteration_public base mode (ctr_batch_public_state base mode n same left right) left.pc left.live right.live
      (a n (Nat.lt_succ_self n)) (b n (Nat.lt_succ_self n))
    exact congrArg₂ List.append (ih earlyS earlyT) step

set_option maxRecDepth 8192 in
theorem ctr_xor_public_trace (base : Val) (mode : CTRIncrement) {s t : Cpu}
    (same : PublicRegisters ctrXorPublicRegisters s t) (pc : s.rip = ctrXorPC base 0)
    (liveS : s.ms = none) (liveT : t.ms = none) (modeArg : s.regs.get .r9 = ctrModeWord mode)
    (scheduleS scheduleT : AES128Schedule)
    (a : CtrXorLeafAccess base s mode scheduleS) (b : CtrXorLeafAccess base t mode scheduleT) :
    ctrXorEvents s mode = ctrXorEvents t mode := by
  have head := xor_setup_public same liveS liveT
  have left := ctr_xor_entry_effect base s liveS pc a.counter
  have right := ctr_xor_entry_effect base t liveT (same.pc.symm.trans pc) b.counter
  have modeArgT := (same.values .r9 (by simp [ctrXorPublicRegisters])).symm.trans modeArg
  have ready : PublicRegisters ctrLoopPublicRegisters (ctrXorStart s) (ctrXorStart t) := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [ctrLoopPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · rw [left.stack, right.stack, ctrXorStack, ctrXorStack, Crypto.Poly1305.X86_64.callerStack,
        Crypto.Poly1305.X86_64.callerStack, same.values .rsp (by simp [ctrXorPublicRegisters])]
    · rw [left.schedule, right.schedule, same.values .rdi (by simp [ctrXorPublicRegisters])]
    · rw [left.source, right.source, same.values .rdx (by simp [ctrXorPublicRegisters])]
    · rw [left.target, right.target, same.values .rcx (by simp [ctrXorPublicRegisters])]
    · rw [left.count, right.count, same.values .r8 (by simp [ctrXorPublicRegisters])]
  have count : ctrBatches (ctrXorStart s) = ctrBatches (ctrXorStart t) := by
    unfold ctrBatches ctrRemaining
    rw [ready.values .r13 (by simp [ctrLoopPublicRegisters])]
  have rightAccess (i : Nat) (within : i < ctrBatches (ctrXorStart s)) :
      CtrIterationAccess base (runCtrBatches (ctrXorStart t) mode i) mode := b.iterations.iteration i (count ▸ within)
  have modes := left.mode.trans modeArg
  have modet := right.mode.trans modeArgT
  have loop := ctr_batches_public base mode (ctrBatches (ctrXorStart s)) ready left.pc left.live right.live modes modet
    a.iterations.iteration rightAccess
  have doneS := ctr_batches_effect base (ctrXorStart s) mode (ctrBatches (ctrXorStart s)) left.live left.pc modes a.iterations.iteration
  have doneT := ctr_batches_effect base (ctrXorStart t) mode (ctrBatches (ctrXorStart t)) right.live right.pc modet b.iterations.iteration
  obtain ⟨regsS, _, _, atS, exitS⟩ := ctr_loop_exhausted base (ctrXorStart s) mode left.live left.pc modes a.iterations.iteration a.exit
  obtain ⟨regsT, _, _, atT, exitT⟩ := ctr_loop_exhausted base (ctrXorStart t) mode right.live right.pc modet b.iterations.iteration b.exit
  have guard := ctr_empty_check_public (doneS.pc.trans doneT.pc.symm) atS atT
  have stack : (ctrXorBeforeReturn (ctrXorStart s) mode).regs.get .rsp = (ctrXorBeforeReturn (ctrXorStart t) mode).regs.get .rsp := by
    rw [regsS, regsT, doneS.stack, doneT.stack]
    exact ready.values .rsp (by simp [ctrLoopPublicRegisters])
  have back := caller_return_public 72#64 4 (exitS.trans exitT.symm) stack atS atT
  unfold ctrXorEvents
  simp only [← count]
  rw [head, loop]
  have branch : observations ctrEmptyCheck (runCtrBatches (ctrXorStart s) mode (ctrBatches (ctrXorStart s))) =
    observations ctrEmptyCheck (runCtrBatches (ctrXorStart t) mode (ctrBatches (ctrXorStart s))) := by
    simpa only [← count] using guard
  rw [branch, ctrXorBody, ctrXorBody, back]

end Crypto.AES128CTR.X86_64
