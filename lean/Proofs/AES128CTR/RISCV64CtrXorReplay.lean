import Proofs.AES128CTR.RISCV64CtrIterationReplay
import Proofs.AES128CTR.RISCV64CtrXorLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Reference (AES128Schedule)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave)

def ctrXorSetupCode : List Op :=
  (callerEnter 64).map Op.core ++ ctrXorArguments ++ loadCounterWordCode false ++ loadCounterWordCode true

set_option maxRecDepth 8192 in
theorem ctr_xor_fragments_checked :
    checkFragment .xor 0 ctrXorSetupCode = true ∧
    checkFragment .xor 0x1c8 ((callerLeave 64).map Op.core) = true := by
  decide +kernel

private theorem ctr_xor_setup_code (s : CPU) : runDecoded ctrXorSetupCode s = ctrXorStart s := by
  unfold ctrXorSetupCode ctrXorStart runLoadCounter ctrXorPrepared ctrXorEnter
  rw [run_append, run_append, run_append, run_core, run_append]

private theorem copy_count_bounded (base : BitVec 64) (s : CPU)
    (encryptPC : (ctrCipherBatch s).pc = ctrXorPC base 0x178) :
    ctrCopyCount (ctrIterationCopy s) ≤ 64 := by
  have setup := ctr_copy_setup_effect base (ctrCipherBatch s) encryptPC
  have h : (ctrIterationCopy s).reg 6#5 = BitVec.ofNat 64 (ctrChunkSize (ctrCipherBatch s)) := setup.1
  have bound : ctrChunkSize (ctrCipherBatch s) ≤ 64 := Nat.min_le_left _ _
  unfold ctrCopyCount
  rwa [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem iteration_cipher_return (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0xba)
    (aligned : base.toNat % 2 = 0) (access : CtrIterationAccess s) : (ctrCipherBatch s).pc = ctrXorPC base 0x178 := by
  obtain ⟨zero, _, cursor, _⟩ := ctr_batch_start_effect base s pc access.active
  have positioned := (ctr_stage_batch_effect base (ctrBatchStart s) 4 (by decide) zero cursor).pc
  have call : (ctrStaged s).pc = ctrXorPC base 0x170 := by rw [ctrStaged, positioned, if_pos rfl]
  exact (ctr_encrypt_batch_effect base (ctrStaged s) call aligned access.encrypt).pc

def ctrBatchesEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => ctrBatchesEvents s n ++ iterationEvents (runCtrBatches s n)

def ctrXorEvents (s : CPU) : List (List Access) :=
  let start := ctrXorStart s
  let n := ctrBatches start
  (((observations ctrXorSetupCode s ++ ctrBatchesEvents start n) ++ observations [ctrEmptyCheck] (runCtrBatches start n)) ++
    observations ((callerLeave 64).map Op.core) (ctrXorBody s))

set_option maxRecDepth 8192 in
theorem ctr_batches_observed (base : BitVec 64) (s : CPU) (n cipherBudget : Nat)
    (pc : s.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0)
    (execute : ∀ i < n, CtrIterationAccess (runCtrBatches s i))
    (access : ∀ i < n, ∀ {events}, CtrNativeRun base s events (runCtrBatches s i) →
      CtrIterationReplayAccess base (runCtrBatches s i))
    (cipher : ∀ i < n, ∀ {events}, CtrNativeRun base s events (runCtrBatches s i) →
      CtrIterationCipher base (runCtrBatches s i) cipherBudget)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (ctrBatchesEvents s n) (runCtrBatches s n) ∧ (ctrBatchesEvents s n).length ≤ (344 + cipherBudget) * n := by
  induction n with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let prior := runCtrBatches s n
    have earlier (i : Nat) (inside : i < n) : CtrIterationAccess (runCtrBatches s i) := execute i (by omega)
    obtain ⟨ran, frontBound⟩ := ih earlier (fun i h {_} run => access i (by omega) run)
      (fun i h {_} run => cipher i (by omega) run)
    have grants := access n (by omega) ran
    have progress := ctr_batches_effect base s n pc aligned earlier
    obtain ⟨step, stepBound⟩ := ctr_iteration_observed base prior progress.pc aligned grants (ran.keeps_code loaded)
      (ran.keeps_exec entry) cipherBudget (cipher n (by omega) ran)
    have copied := copy_count_bounded base prior (iteration_cipher_return base prior progress.pc aligned grants.execute)
    refine ⟨ran.append step, ?_⟩
    rw [ctrBatchesEvents, List.length_append, Nat.mul_succ]
    change (ctrBatchesEvents s n).length + (iterationEvents prior).length ≤ _
    omega

structure CtrXorReplayAccess (base : BitVec 64) (s : CPU) (schedule : AES128Schedule) : Prop where
  helper : CtrXorLeafAccess s schedule
  setup : DataGrants ctrXorSetupCode s
  iteration : ∀ i < ctrBatches (ctrXorStart s), ∀ {events}, CtrNativeRun base s events (runCtrBatches (ctrXorStart s) i) →
    CtrIterationReplayAccess base (runCtrBatches (ctrXorStart s) i)
  leave : ∀ {events}, CtrNativeRun base s events (ctrXorBody s) → DataGrants ((callerLeave 64).map Op.core) (ctrXorBody s)

attribute [local irreducible] ctrXorStart ctrXorBody

set_option maxRecDepth 8192 in
theorem ctr_xor_observed (base : BitVec 64) (s : CPU) (schedule : AES128Schedule) (input : ByteArray) (cipherBudget : Nat)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0) (ret : (s.reg 1#5).toNat % 2 = 0)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (length : input.size = (s.reg 14#5).toNat)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read8 (atByte (s.reg 12#5) i) = input[i].toBitVec)
    (access : CtrXorReplayAccess base s schedule)
    (cipher : ∀ i < ctrBatches (ctrXorStart s), ∀ {events}, CtrNativeRun base s events (runCtrBatches (ctrXorStart s) i) →
      CtrIterationCipher base (runCtrBatches (ctrXorStart s) i) cipherBudget) :
    CtrNativeRun base s (ctrXorEvents s) (executeCtrXor s) ∧
      (ctrXorEvents s).length ≤ 79 + (344 + cipherBudget) * ctrBatches (ctrXorStart s) ∧
      CtrXorLeafResult s (executeCtrXor s) schedule input := by
  let start := ctrXorStart s
  let finished := runCtrBatches start (ctrBatches start)
  let returned := ctrXorBody s
  have opened := fragment_observed ctr_xor_fragments_checked.1
    (pc.trans (xor_at base _)) loaded entry access.setup
  rw [ctr_xor_setup_code] at opened
  have initialized := ctr_xor_entry_effect base s pc access.helper.counter
  obtain ⟨ran, effects⟩ := ctr_batches_observed base start (ctrBatches start) cipherBudget initialized.pc aligned
    access.helper.iterations.iteration (fun i h {_} run => access.iteration i h (opened.append run))
    (fun i h {_} run => cipher i h (opened.append run)) (opened.keeps_code loaded) (opened.keeps_exec entry)
  have through := opened.append ran
  have progress := ctr_batches_effect base start (ctrBatches start) initialized.pc aligned access.helper.iterations.iteration
  have exhaustion := ctr_loop_exhausted base start initialized.pc aligned access.helper.iterations.iteration
  have guardData : DataGrants [ctrEmptyCheck] finished := ⟨rfl, True.intro⟩
  have guard := fragment_observed ctr_iteration_fragments_checked.1
    (progress.pc.trans (xor_at base _)) (through.keeps_code loaded) (through.keeps_exec entry) guardData
  have guardRun : CtrNativeRun base finished (observations [ctrEmptyCheck] finished) returned := by simpa only [returned, ctrXorBody] using guard
  have atReturn : returned.pc = ctrXorPC base 0x1c8 := by
    unfold returned ctrXorBody
    rw [exhaustion.1]
  have before := through.append guardRun
  have leaves := fragment_observed ctr_xor_fragments_checked.2
    (atReturn.trans (xor_at base _)) (before.keeps_code loaded) (before.keeps_exec entry) (access.leave before)
  rw [run_core] at leaves
  have saved : CtrNativeRun base returned (observations ((callerLeave 64).map Op.core) returned) (executeCtrXor s) := leaves
  refine ⟨before.append saved, ?_, ctr_xor_leaf_effect base s schedule input pc aligned ret length encoded access.helper⟩
  simp only [ctrXorEvents, List.length_append, observations_length, List.length_singleton,
    show ctrXorSetupCode.length = 63 by decide +kernel, show ((callerLeave 64).map Op.core).length = 15 by decide +kernel]
  dsimp only [start] at effects
  omega

theorem ctr_xor_native (base : BitVec 64) (s : CPU) (schedule : AES128Schedule) (input : ByteArray) (cipherBudget : Nat)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0) (ret : (s.reg 1#5).toNat % 2 = 0)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (length : input.size = (s.reg 14#5).toNat)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read8 (atByte (s.reg 12#5) i) = input[i].toBitVec)
    (access : CtrXorReplayAccess base s schedule)
    (cipher : ∀ i < ctrBatches (ctrXorStart s), ∀ {events}, CtrNativeRun base s events (runCtrBatches (ctrXorStart s) i) →
      CtrIterationCipher base (runCtrBatches (ctrXorStart s) i) cipherBudget) :
    ∃ events, CtrNativeRun base s events (executeCtrXor s) ∧
      events.length ≤ 79 + (344 + cipherBudget) * ctrBatches (ctrXorStart s) ∧
      CtrXorLeafResult s (executeCtrXor s) schedule input :=
  ⟨_, ctr_xor_observed base s schedule input cipherBudget pc aligned ret loaded entry length encoded access cipher⟩

set_option maxRecDepth 8192 in
private theorem ctr_batches_public (base : BitVec 64) {s t : CPU} (same : PublicFlow ctrLoopPublicRegisters s t)
    (pc : s.pc = ctrXorPC base 0xba) (aligned : base.toNat % 2 = 0) (n : Nat)
    (a : ∀ i < n, CtrIterationAccess (runCtrBatches s i)) (b : ∀ i < n, CtrIterationAccess (runCtrBatches t i)) :
    ctrBatchesEvents s n = ctrBatchesEvents t n ∧ PublicFlow ctrLoopPublicRegisters (runCtrBatches s n) (runCtrBatches t n) := by
  induction n with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have left (i : Nat) (h : i < n) := a i (by omega)
    have right (i : Nat) (h : i < n) := b i (by omega)
    have run := ih left right
    have step := ctr_iteration_public_trace base run.2 (ctr_batches_effect base s n pc aligned left).pc aligned
      (a n (by omega)) (b n (by omega))
    exact ⟨congrArg₂ List.append run.1 step.1, step.2⟩

def ctrXorPublicRegisters : List Reg := [0#5, 2#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5]

set_option maxRecDepth 8192 in
theorem ctr_xor_public_trace (base : BitVec 64) {s t : CPU} (same : PublicFlow ctrXorPublicRegisters s t)
    (pc : s.pc = ctrXorPC base 0) (aligned : base.toNat % 2 = 0) (scheduleS scheduleT : AES128Schedule)
    (a : CtrXorLeafAccess s scheduleS) (b : CtrXorLeafAccess t scheduleT) :
    ctrXorEvents s = ctrXorEvents t := by
  have setup := public_fragment (ops := ctrXorSetupCode) (selected := ctrLoopPublicRegisters) (by decide +kernel) same
  have opened := setup.2
  rw [ctr_xor_setup_code, ctr_xor_setup_code] at opened
  have batches : ctrBatches (ctrXorStart s) = ctrBatches (ctrXorStart t) := by
    unfold ctrBatches ctrRemaining
    rw [opened.regs 20#5 (by simp [ctrLoopPublicRegisters])]
  have openS := ctr_xor_entry_effect base s pc a.counter
  have right (i : Nat) (h : i < ctrBatches (ctrXorStart s)) :
      CtrIterationAccess (runCtrBatches (ctrXorStart t) i) := b.iterations.iteration i (batches ▸ h)
  have body := ctr_batches_public base opened openS.pc aligned (ctrBatches (ctrXorStart s)) a.iterations.iteration right
  have guard := public_fragment (ops := [ctrEmptyCheck]) (selected := [2#5]) (by decide +kernel) body.2
  have restore : PublicFlow [2#5] (ctrXorBody s) (ctrXorBody t) := by
    unfold ctrXorBody ctrXorBeforeReturn
    rw [← batches]
    exact guard.2
  let prefixCode := ((callerLeave 64).map Op.core).take 14
  let ret : Op := .core (Crypto.Poly1305.RISCV64.scalar .ret 2)
  have leaves : (callerLeave 64).map Op.core = prefixCode ++ [ret] := by decide +kernel
  have finish : observations ((callerLeave 64).map Op.core) (ctrXorBody s) =
      observations ((callerLeave 64).map Op.core) (ctrXorBody t) := by
    rw [leaves]
    exact public_final_fetch (by decide +kernel) restore (fun _ => rfl)
  unfold ctrXorEvents
  simp only [← batches]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append setup.1 body.1) guard.1) finish

end Crypto.AES128CTR.RISCV64
