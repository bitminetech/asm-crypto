import Proofs.AES128CTR.ARM64CTRLoop
import Proofs.AES128CTR.ARM64CounterReplay
import Proofs.AES128CTR.ARM64CopyTrace
import Proofs.AES128CTR.ARM64EncryptReplay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine stepEvents)

def batchCallArguments : List Arm64.Instr := batchEncryptCall.take 2

set_option maxRecDepth 8192 in
theorem ctr_batch_replay_bound :
    checkStraightLine (routineImage ctrXorInstructions) 0x40 [ctrExhausted] = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x44 [initializeBatchIndex] = true ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x7c batchCallArguments = true ∧
    CtrRoutine.xor.decode 0x84 = some (.bl 0x7c#64) ∧
    BitVec.ofNat 64 CtrRoutine.xor.offset + (0x84#64 + 0x7c#64) = BitVec.ofNat 64 CtrRoutine.encrypt.offset ∧
    checkStraightLine (routineImage ctrXorInstructions) 0x88 copySetup = true := by
  decide +kernel

private theorem ctr_start_decoded (s : Arm64.State) :
    ctrBatchStart s = runDecoded [initializeBatchIndex] (runDecoded [ctrExhausted] s) := rfl

private theorem batch_call_arguments (s : Arm64.State) :
    let out := runDecoded batchCallArguments s
    out.status = s.status ∧ out.pc = s.pc + 8#64 := by
  exact ⟨rfl, by change s.pc + 4#64 + 4#64 = _; simp [BitVec.add_assoc]⟩

attribute [local irreducible] runDecoded ctrBatchStart runBatch executeEncrypt4

private def ctrIterationStartEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents [ctrExhausted] s ++ decodedEvents [initializeBatchIndex] (runDecoded [ctrExhausted] s)

private def batchCallEvents (s : Arm64.State) : List InstructionObservation :=
  let staged := runBatch s 4
  decodedEvents batchCallArguments staged ++ [instructionObservation (.bl 0x7c#64) (runDecoded batchCallArguments staged)]

private def batchEncryptEvents (s : Arm64.State) : List InstructionObservation :=
  (counterBatchEvents s 4 ++ batchCallEvents s) ++ encrypt4Events (batchEncryptEntry s)

def ctrIterationEvents (s : Arm64.State) : List InstructionObservation :=
  ((ctrIterationStartEvents s ++ batchEncryptEvents (ctrBatchStart s)) ++ decodedEvents copySetup (ctrCipherBatch s)) ++
    copyChunkEvents (ctrIterationCopy s)

def ctrBatchesEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => ctrBatchesEvents s n ++ ctrIterationEvents (runCtrBatches s n)

theorem ctr_batch_start_observed (base : BitVec 64) (s : Arm64.State) (nonempty : s.readReg64 .x22 ≠ 0#64)
    (pc : s.pc = CtrRoutine.xor.address base + 0x40#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (ctrIterationStartEvents s) (ctrBatchStart s) := by
  let test := runDecoded [ctrExhausted] s
  have atTest := exhausted_effect s
  have after : test.pc = CtrRoutine.xor.address base + 0x44#64 := by
    change (runDecoded [ctrExhausted] s).pc = _
    rw [atTest, if_neg nonempty]
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have tested : test.status = .Running := by
    change (runDecoded [ctrExhausted] s).status = _
    rw [atTest]
    exact live
  have branch := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.1 pc loaded tested
  have done : (runDecoded [initializeBatchIndex] test).status = .Running := by
    rw [← ctr_start_decoded]
    exact (ctr_batch_start_effect s nonempty).2.2.2.1.trans live
  have init := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.2.1 after (branch.keeps_code loaded) done
  rw [ctr_start_decoded]
  exact branch.append init

theorem batch_encrypt_entry_observed (base : BitVec 64) (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (pc : s.pc = CtrRoutine.xor.address base + 0x48#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (counterBatchEvents s 4 ++ batchCallEvents s) (batchEncryptEntry s) ∧
      (batchEncryptEntry s).pc = CtrRoutine.encrypt.address base := by
  let staged := runBatch s 4
  have front := counter_batch_observed base s 4 (by decide) zero writes pc live loaded
  obtain ⟨_, _, _, _, status, cursor, _⟩ := run_batch_effect s 4 (by decide) zero writes
  have atArgs : staged.pc = CtrRoutine.xor.address base + 0x7c#64 := by
    rw [cursor, if_pos rfl, pc, BitVec.add_assoc]
    rfl
  obtain ⟨argStatus, argPC⟩ := batch_call_arguments staged
  have atCall : (runDecoded batchCallArguments staged).pc = CtrRoutine.xor.address base + 0x84#64 := by
    rw [argPC, atArgs, BitVec.add_assoc]
    rfl
  have active := argStatus.trans (status.trans live)
  have args := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.2.2.1 atArgs (front.keeps_code loaded) active
  obtain ⟨call, callPC, _, _⟩ := native_call (caller := .xor) (callee := .encrypt) (site := 0x84) (d := 0x7c#64) atCall (by decide)
    (args.keeps_code (front.keeps_code loaded)) active ctr_batch_replay_bound.2.2.2.1 ctr_batch_replay_bound.2.2.2.2.1
  have entry : Crypto.ChaCha20.ARM64.execute (.bl 0x7c#64) (runDecoded batchCallArguments staged) = batchEncryptEntry s := by
    unfold batchEncryptEntry
    simp only [show batchEncryptCall = batchCallArguments ++ [.bl 0x7c#64] by rfl, Crypto.Poly1305.ARM64.run_append, runDecoded]
    rfl
  rw [entry] at call callPC
  exact ⟨front.append (args.append call), callPC⟩

private theorem batch_encrypt_observed (base : BitVec 64) (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (frame : EncryptFrameAccess (batchEncryptEntry s)) (calls : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry s)))
    (pc : s.pc = CtrRoutine.xor.address base + 0x48#64) (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (batchEncryptEvents s) (executeCtrBatch s) := by
  obtain ⟨before, callPC⟩ := batch_encrypt_entry_observed base s zero writes pc live loaded
  have cipher := encrypt4_native_observed base _ frame calls callPC before.done_running (before.keeps_code loaded)
  exact before.append cipher

theorem ctr_iteration_observed (base : BitVec 64) (s : Arm64.State) (access : CtrIterationAccess s)
    (pc : s.pc = CtrRoutine.xor.address base + 0x40#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (ctrIterationEvents s) (runCtrIteration s) := by
  let start := ctrBatchStart s
  let encrypted := ctrCipherBatch s
  let ready := ctrIterationCopy s
  have entry := ctr_batch_start_observed base s access.active pc live loaded
  obtain ⟨zero, mem, sp, status, startPC, _⟩ := ctr_batch_start_effect s access.active
  have writes (i : Fin 8) : start.mem.canWrite (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem, sp]
    exact access.stageWrite i
  have atBatch : start.pc = CtrRoutine.xor.address base + 0x48#64 := by
    rw [startPC, pc, BitVec.add_assoc]
    rfl
  have encrypt := batch_encrypt_observed base start zero writes access.frame access.calls atBatch (status.trans live)
    (entry.keeps_code loaded)
  have front := entry.append encrypt
  obtain ⟨_, _, link, _, _, _, entryStatus⟩ := batch_encrypt_entry_effect start zero writes
  obtain ⟨_, _, cipherStatus, cipherPC, _, _⟩ := encrypt4_execution_effect (batchEncryptEntry start) access.frame access.calls
  have atCopy : encrypted.pc = CtrRoutine.xor.address base + 0x88#64 := by
    change (executeEncrypt4 (batchEncryptEntry start)).pc = _
    rw [cipherPC, link, atBatch, BitVec.add_assoc]
    rfl
  obtain ⟨_, _, _, _, _, _, _, copyStatus, copyPC, _⟩ := copy_setup_effect encrypted
  have active : ready.status = .Running := copyStatus.trans (cipherStatus.trans (entryStatus.trans (status.trans live)))
  have setup := native_observed_fragment (routine := .xor) ctr_batch_replay_bound.2.2.2.2.2 atCopy
    (front.keeps_code loaded) active
  have before := front.append setup
  have atWords : ready.pc = CtrRoutine.xor.address base + 0x9c#64 := by
    change (runDecoded copySetup encrypted).pc = _
    rw [copyPC, atCopy, BitVec.add_assoc]
    rfl
  have copy := copy_chunk_native base ready access.copy atWords active (before.keeps_code loaded)
  exact before.append copy

theorem ctr_batches_observed (base : BitVec 64) (s : Arm64.State) (count : Nat)
    (access : ∀ i < count, CtrIterationAccess (runCtrBatches s i))
    (pc : s.pc = CtrRoutine.xor.address base + 0x40#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (ctrBatchesEvents s count) (runCtrBatches s count) := by
  induction count with
  | zero => exact .nil _ live
  | succ n ih =>
    let prior := runCtrBatches s n
    have earlier : ∀ i < n, CtrIterationAccess (runCtrBatches s i) := fun i h => access i (by omega)
    have before := ih earlier
    obtain ⟨_, _, _, _, _, _, _, status, cursor⟩ := ctr_batches_effect s n earlier
    have next := ctr_iteration_observed base prior (access n (by omega)) (cursor.trans pc)
      (status.trans live) (before.keeps_code loaded)
    exact before.append next

theorem ctr_batches_replay (base : BitVec 64) (s : Arm64.State) (count : Nat)
    (access : ∀ i < count, CtrIterationAccess (runCtrBatches s i))
    (pc : s.pc = CtrRoutine.xor.address base + 0x40#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (runCtrBatches s count) :=
  ⟨ctrBatchesEvents s count, ctr_batches_observed base s count access pc live loaded⟩

def ctrIterationBudget : Nat := 2 + (44 + 3 + encrypt4Budget) + 5 + 116

theorem ctr_iteration_event_bound (s : Arm64.State) (access : CtrIterationAccess s) :
    (ctrIterationEvents s).length ≤ ctrIterationBudget := by
  simp only [ctrIterationEvents, ctrIterationStartEvents, batchEncryptEvents, batchCallEvents, List.length_append,
    decodedEvents_length, List.length_singleton]
  have count := counter_batch_event_bound (ctrBatchStart s) 4
  have cipher := encrypt4_event_bound (batchEncryptEntry (ctrBatchStart s))
  have copy := copy_chunk_event_bound (ctrIterationCopy s) access.copy.bounded
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right count 3) cipher) 2) 5) copy

theorem ctr_batches_event_bound (s : Arm64.State) (n : Nat)
    (access : ∀ i < n, CtrIterationAccess (runCtrBatches s i)) : (ctrBatchesEvents s n).length ≤ n * ctrIterationBudget := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [ctrBatchesEvents, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i relevant => access i (by omega))) (ctr_iteration_event_bound _ (access n (by omega)))

structure CtrBatchPublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  schedule : s.readReg64 .x19 = t.readReg64 .x19
  source : s.readReg64 .x20 = t.readReg64 .x20
  target : s.readReg64 .x21 = t.readReg64 .x21
  remaining : s.readReg64 .x22 = t.readReg64 .x22
  mode : s.readReg64 .x23 = t.readReg64 .x23

set_option maxRecDepth 8192 in
private theorem ctr_batch_encrypt_public {base : BitVec 64} {s t : Arm64.State}
    (pc : s.pc = CtrRoutine.xor.address base + 0x48#64) (same : PublicRegisters [9#5, 23#5] s t)
    (schedule : s.readReg64 .x19 = t.readReg64 .x19)
    (zeroS : batchIndex s = 0#64) (zeroT : batchIndex t = 0#64)
    (writesS : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writesT : ∀ i : Fin 8, t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (frameS : EncryptFrameAccess (batchEncryptEntry s)) (frameT : EncryptFrameAccess (batchEncryptEntry t))
    (callsS : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry s)))
    (callsT : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry t)))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : batchEncryptEvents s = batchEncryptEvents t := by
  have staged := counter_batch_public_trace 4 (by decide) same pc zeroS zeroT writesS writesT liveS liveT codeS codeT
  obtain ⟨frontS, callPC⟩ := batch_encrypt_entry_observed base s zeroS writesS pc liveS codeS
  obtain ⟨frontT, _⟩ := batch_encrypt_entry_observed base t zeroT writesT (same.pc.symm.trans pc) liveT codeT
  obtain ⟨bufferS, scheduleS, linkS, pcS, _, spS, _⟩ := batch_encrypt_entry_effect s zeroS writesS
  obtain ⟨bufferT, scheduleT, linkT, pcT, _, spT, _⟩ := batch_encrypt_entry_effect t zeroT writesT
  have args : PublicRegisters [0#5, 1#5, 30#5] (batchEncryptEntry s) (batchEncryptEntry t) := by
    refine ⟨pcS.trans ((congrArg (· + 184#64) same.pc).trans pcT.symm), spS.trans (same.stack.trans spT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact scheduleS.trans (schedule.trans scheduleT.symm)
    · exact bufferS.trans (same.stack.trans bufferT.symm)
    · exact linkS.trans ((congrArg (· + 64#64) same.pc).trans linkT.symm)
  have cipher := encrypt4_public_trace args callPC frameS frameT callsS callsT frontS.done_running frontT.done_running
    (frontS.keeps_code codeS) (frontT.keeps_code codeT)
  obtain ⟨_, _, _, workSpS, _, workPCS, _⟩ := run_batch_effect s 4 (by decide) zeroS writesS
  obtain ⟨_, _, _, workSpT, _, workPCT, _⟩ := run_batch_effect t 4 (by decide) zeroT writesT
  have stagedPC : (runBatch s 4).pc = (runBatch t 4).pc := by rw [workPCS, workPCT, same.pc]
  have stagedSP : (runBatch s 4).sp = (runBatch t 4).sp := workSpS.trans (same.stack.trans workSpT.symm)
  have call : batchCallEvents s = batchCallEvents t := by
    let u := runBatch s 4
    let v := runBatch t 4
    have arguments (w : Arm64.State) : decodedEvents batchCallArguments w = stepEvents w.pc w.sp [[], []] := rfl
    have stack (w : Arm64.State) : (runDecoded batchCallArguments w).sp = w.sp := by
      change (runDecoded [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0, .addSubImm .W64 .ADD .x1 .sp 0#12 false] w).sp = w.sp
      simp only [runDecoded]
      rfl
    have head : decodedEvents batchCallArguments u = decodedEvents batchCallArguments v := by
      rw [arguments, arguments, show u.pc = v.pc from stagedPC, show u.sp = v.sp from stagedSP]
    have jumpPC : (runDecoded batchCallArguments u).pc = (runDecoded batchCallArguments v).pc :=
      (batch_call_arguments u).2.trans ((congrArg (· + 8#64) stagedPC).trans (batch_call_arguments v).2.symm)
    have jump := call_observation_public 0x7c#64 jumpPC ((stack u).trans (stagedSP.trans (stack v).symm))
    exact congrArg₂ List.append head (congrArg (fun event => [event]) jump)
  exact congrArg₂ List.append (congrArg₂ List.append staged call) cipher

private theorem ctr_batch_staging_writes (s : Arm64.State) (a : CtrIterationAccess s) :
    ∀ i : Fin 8, (ctrBatchStart s).mem.canWrite ((ctrBatchStart s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  obtain ⟨_, mem, sp, _⟩ := ctr_batch_start_effect s a.active
  intro i
  rw [mem, sp]
  exact a.stageWrite i

private theorem ctr_iteration_cipher_public {s t : Arm64.State} (same : CtrBatchPublic s t)
    (accessS : CtrIterationAccess s) (accessT : CtrIterationAccess t) : CtrBatchPublic (ctrCipherBatch s) (ctrCipherBatch t) := by
  let startedS := ctrBatchStart s
  let startedT := ctrBatchStart t
  obtain ⟨indexS, _, stackS, _, pcS, srcS, dstS, countS, regsS⟩ := ctr_batch_start_effect s accessS.active
  obtain ⟨indexT, _, stackT, _, pcT, srcT, dstT, countT, regsT⟩ := ctr_batch_start_effect t accessT.active
  have writesS := ctr_batch_staging_writes s accessS
  have writesT := ctr_batch_staging_writes t accessT
  obtain ⟨keyS, sourceS, targetS, leftS, modeS, _⟩ := ctr_batch_registers startedS indexS writesS accessS.frame accessS.calls
  obtain ⟨keyT, sourceT, targetT, leftT, modeT, _⟩ := ctr_batch_registers startedT indexT writesT accessT.frame accessT.calls
  obtain ⟨_, _, linkS, _, _, savedS, _⟩ := batch_encrypt_entry_effect startedS indexS writesS
  obtain ⟨_, _, linkT, _, _, savedT, _⟩ := batch_encrypt_entry_effect startedT indexT writesT
  obtain ⟨_, outSpS, _, outPcS, _⟩ := encrypt4_execution_effect (batchEncryptEntry startedS) accessS.frame accessS.calls
  obtain ⟨_, outSpT, _, outPcT, _⟩ := encrypt4_execution_effect (batchEncryptEntry startedT) accessT.frame accessT.calls
  have pc := pcS.trans ((congrArg (· + 8#64) same.pc).trans pcT.symm)
  have sp := stackS.trans (same.stack.trans stackT.symm)
  exact ⟨(outPcS.trans linkS).trans ((congrArg (· + 64#64) pc).trans (outPcT.trans linkT).symm),
    (outSpS.trans savedS).trans (sp.trans (outSpT.trans savedT).symm),
    (keyS.trans regsS.1).trans (same.schedule.trans (keyT.trans regsT.1).symm),
    (sourceS.trans srcS).trans (same.source.trans (sourceT.trans srcT).symm),
    (targetS.trans dstS).trans (same.target.trans (targetT.trans dstT).symm),
    (leftS.trans countS).trans (same.remaining.trans (leftT.trans countT).symm),
    (modeS.trans regsS.2.1).trans (same.mode.trans (modeT.trans regsT.2.1).symm)⟩

private theorem ctr_iteration_start_events (s : Arm64.State) (active : s.readReg64 .x22 ≠ 0#64) :
    ctrIterationStartEvents s = stepEvents s.pc s.sp [[], []] := by
  have branch : runDecoded [ctrExhausted] s = s.setPC (s.pc + 4#64) := by rw [exhausted_effect, if_neg active]
  unfold ctrIterationStartEvents
  rw [branch]
  simp [decodedEvents, instructionObservation, ctrExhausted, stepEvents,
    Crypto.Poly1305.ARM64.nextEvent, Crypto.ARM64.Imported.dataAccesses, Arm64.execInstWithSvc, Arm64.State.readReg,
    Arm64.State.setPC, Arm64.State.advancePC, active, initializeBatchIndex]

set_option maxRecDepth 8192 in
theorem ctr_iteration_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : CtrBatchPublic s t) (pc : s.pc = CtrRoutine.xor.address base + 0x40#64)
    (accessS : CtrIterationAccess s) (accessT : CtrIterationAccess t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    ctrIterationEvents s = ctrIterationEvents t ∧ CtrBatchPublic (runCtrIteration s) (runCtrIteration t) := by
  let startS := ctrBatchStart s
  let startT := ctrBatchStart t
  let encryptedS := ctrCipherBatch s
  let encryptedT := ctrCipherBatch t
  obtain ⟨zeroS, _, stackS, _, cursorS, _, _, _, regsS⟩ := ctr_batch_start_effect s accessS.active
  obtain ⟨zeroT, _, stackT, _, cursorT, _, _, _, regsT⟩ := ctr_batch_start_effect t accessT.active
  have head : ctrIterationStartEvents s = ctrIterationStartEvents t := by
    rw [ctr_iteration_start_events s accessS.active, ctr_iteration_start_events t accessT.active, same.pc, same.stack]
  have pathS := ctr_batch_start_observed base s accessS.active pc liveS codeS
  have pathT := ctr_batch_start_observed base t accessT.active (same.pc.symm.trans pc) liveT codeT
  have atStart : startS.pc = CtrRoutine.xor.address base + 0x48#64 := by rw [cursorS, pc, BitVec.add_assoc]; rfl
  have known : PublicRegisters [9#5, 23#5] startS startT := by
    refine ⟨cursorS.trans ((congrArg (· + 8#64) same.pc).trans cursorT.symm), stackS.trans (same.stack.trans stackT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact zeroS.trans zeroT.symm
    · exact regsS.2.1.trans (same.mode.trans regsT.2.1.symm)
  have key := regsS.1.trans (same.schedule.trans regsT.1.symm)
  have batch := ctr_batch_encrypt_public atStart known key zeroS zeroT (ctr_batch_staging_writes s accessS)
    (ctr_batch_staging_writes t accessT) accessS.frame accessT.frame accessS.calls accessT.calls
    pathS.done_running pathT.done_running (pathS.keeps_code codeS) (pathT.keeps_code codeT)
  have encrypted := ctr_iteration_cipher_public same accessS accessT
  have setupEvents (u : Arm64.State) : decodedEvents copySetup u = stepEvents u.pc u.sp [[], [], [], [], []] := rfl
  have setup : decodedEvents copySetup encryptedS = decodedEvents copySetup encryptedT := by
    rw [setupEvents, setupEvents, encrypted.pc, encrypted.stack]
  obtain ⟨countS, _, streamS, sourceS, targetS, _, spS, _, copyPCS, frameS⟩ := copy_setup_effect encryptedS
  obtain ⟨countT, _, streamT, sourceT, targetT, _, spT, _, copyPCT, frameT⟩ := copy_setup_effect encryptedT
  have atCopy : CopyPublic (ctrIterationCopy s) (ctrIterationCopy t) := by
    refine ⟨copyPCS.trans ((congrArg (· + 20#64) encrypted.pc).trans copyPCT.symm), spS.trans (encrypted.stack.trans spT.symm),
      sourceS.trans (encrypted.source.trans sourceT.symm), streamS.trans (encrypted.stack.trans streamT.symm),
      targetS.trans (encrypted.target.trans targetT.symm), ?_⟩
    exact countS.trans ((congrArg (fun left : BitVec 64 => BitVec.ofNat 64 (min 64 left.toNat)) encrypted.remaining).trans countT.symm)
  obtain ⟨copy, _⟩ := copy_chunk_public _ _ atCopy accessS.copy accessT.copy
  obtain ⟨_, nextSourceS, nextTargetS, nextCountS, _, _, _, finishS, _, nextPCS⟩ := ctr_iteration_raw_effect s accessS
  obtain ⟨_, nextSourceT, nextTargetT, nextCountT, _, _, _, finishT, _, nextPCT⟩ := ctr_iteration_raw_effect t accessT
  obtain ⟨_, _, _, _, _, _, _, _, _, copyFrameS⟩ := copy_chunk_effect (ctrIterationCopy s) accessS.copy
  obtain ⟨_, _, _, _, _, _, _, _, _, copyFrameT⟩ := copy_chunk_effect (ctrIterationCopy t) accessT.copy
  refine ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append head batch) setup) copy,
    ⟨nextPCS.trans (same.pc.trans nextPCT.symm), finishS.trans (same.stack.trans finishT.symm), ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (copyFrameS.1.trans frameS.1).trans (encrypted.schedule.trans (copyFrameT.1.trans frameT.1).symm)
  · rw [nextSourceS, nextSourceT, same.source, same.remaining]
  · rw [nextTargetS, nextTargetT, same.target, same.remaining]
  · rw [nextCountS, nextCountT, same.remaining]
  · exact (copyFrameS.2.1.trans frameS.2.1).trans (encrypted.mode.trans (copyFrameT.2.1.trans frameT.2.1).symm)

set_option maxRecDepth 8192 in
theorem ctr_batches_public_trace {base : BitVec 64} {s t : Arm64.State} (count : Nat)
    (same : CtrBatchPublic s t) (pc : s.pc = CtrRoutine.xor.address base + 0x40#64)
    (accessS : ∀ i < count, CtrIterationAccess (runCtrBatches s i))
    (accessT : ∀ i < count, CtrIterationAccess (runCtrBatches t i))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    ctrBatchesEvents s count = ctrBatchesEvents t count ∧ CtrBatchPublic (runCtrBatches s count) (runCtrBatches t count) := by
  induction count with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have earlierS : ∀ i < n, CtrIterationAccess (runCtrBatches s i) := fun i h => accessS i (by omega)
    have earlierT : ∀ i < n, CtrIterationAccess (runCtrBatches t i) := fun i h => accessT i (by omega)
    obtain ⟨head, next⟩ := ih earlierS earlierT
    have left := ctr_batches_observed base s n earlierS pc liveS codeS
    have right := ctr_batches_observed base t n earlierT (same.pc.symm.trans pc) liveT codeT
    have loop := (ctr_batches_effect s n earlierS).2.2.2.2.2.2.2.2.trans pc
    obtain ⟨tail, out⟩ := ctr_iteration_public_trace next loop (accessS n (by omega)) (accessT n (by omega))
      left.done_running right.done_running (left.keeps_code codeS) (right.keeps_code codeT)
    exact ⟨congrArg₂ List.append head tail, out⟩

end Crypto.AES128CTR.ARM64
