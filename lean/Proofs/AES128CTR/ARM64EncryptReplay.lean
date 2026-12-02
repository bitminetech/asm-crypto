import Proofs.AES128CTR.ARM64EncryptExecution
import Proofs.AES128CTR.ARM64EncryptBitsliceReplay
import Proofs.AES128CTR.ARM64EncryptRoundReplay
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode decodedEvents decodedEvents_append decodedEvents_length
  frameEnterEvents frameReturnEvents save_code_events restore_code_events enteredState enter_code return_code restoreState)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)

def encryptEnterCode : List Arm64.Instr := saveCode 96#64 ++ encryptSetup

set_option maxRecDepth 8192 in
theorem encrypt_replay_bound :
    checkStraightLine (routineImage encrypt4Instructions) 0 encryptEnterCode = true ∧
    checkStraightLine (routineImage encrypt4Instructions) 0x30 [initializeKeyIndex] = true ∧
    checkStraightLine (routineImage encrypt4Instructions) 0x50 [initializeRound] = true ∧
    checkStraightLine (routineImage encrypt4Instructions) 0x88 (restoreCode 96#64) = true := by
  decide +kernel

private theorem encrypt_entry_decoded (s : Arm64.State) : runDecoded encryptEnterCode s = encrypt4BodyEntry s := by
  simp only [encryptEnterCode, run_append, encrypt4BodyEntry]

private theorem clear_key_index (s : Arm64.State) :
    let ready := runDecoded [initializeKeyIndex] s
    ready.status = s.status ∧ ready.pc = s.pc + 4#64 ∧ roundKeyOffset .initial ready = 0#64 ∧
      roundKeyStateBase .initial ready = blocksRegister s ∧ roundKeyBase .initial ready = scheduleRegister s := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem set_round_index (s : Arm64.State) : (runDecoded [initializeRound] s).status = s.status := rfl

attribute [local irreducible] runDecoded applyRoundKey encryptBitslice encryptRounds prepareEncryptRounds

private theorem prepared_state (s : Arm64.State) : prepareEncryptRounds s =
    runDecoded [initializeRound] (applyRoundKey .initial
      (runDecoded [initializeKeyIndex] (encryptBitslice s 0#16 0x84#64)) 8) := by
  unfold prepareEncryptRounds
  rfl

private def encryptBeforeInitialKey (s : Arm64.State) :=
  runDecoded [initializeKeyIndex] (encryptBitslice s 0#16 0x84#64)

private def encryptBeforeRounds (s : Arm64.State) := applyRoundKey .initial (encryptBeforeInitialKey s) 8

def encryptPrepareEvents (s : Arm64.State) : List InstructionObservation :=
  ((encryptTransposeEvents s .forward ++ decodedEvents [initializeKeyIndex] (encryptBitslice s 0#16 0x84#64)) ++
    roundKeyEvents .initial (encryptBeforeInitialKey s) 8) ++ decodedEvents [initializeRound] (encryptBeforeRounds s)

def encryptBodyEvents (s : Arm64.State) : List InstructionObservation :=
  (encryptPrepareEvents s ++ encryptRoundsEvents (prepareEncryptRounds s) 10) ++
    encryptTransposeEvents (encryptRounds (prepareEncryptRounds s) 10) .inverse

def encrypt4Events (s : Arm64.State) : List InstructionObservation :=
  (decodedEvents encryptEnterCode s ++ encryptBodyEvents (encrypt4BodyEntry s)) ++
    decodedEvents (restoreCode 96#64) (executeEncryptBody (encrypt4BodyEntry s))

private theorem encrypt_prepare_event_count (s : Arm64.State) : (encryptPrepareEvents s).length = 219 := by
  simp only [encryptPrepareEvents, List.length_append, List.length_singleton, decodedEvents_length, round_key_event_count,
    encrypt_transpose_event_count]

def encrypt4Budget : Nat := 9 + (219 + 10 * encryptRoundBudget + 161) + 7

theorem encrypt4_event_bound (s : Arm64.State) : (encrypt4Events s).length ≤ encrypt4Budget := by
  simp only [encrypt4Events, encryptBodyEvents, List.length_append, decodedEvents_length, encrypt_prepare_event_count,
    encrypt_transpose_event_count]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
    (encrypt_rounds_event_bound (prepareEncryptRounds (encrypt4BodyEntry s)) 10) 219) 161) 9) 7

private structure EncryptInitialReplay (base : BitVec 64) (s : Arm64.State) : Prop where
  transpose : CtrNativeRun base s (encryptTransposeEvents s .forward) (encryptBitslice s 0#16 0x84#64)
  reset : CtrNativeRun base (encryptBitslice s 0#16 0x84#64) (decodedEvents [initializeKeyIndex] (encryptBitslice s 0#16 0x84#64))
    (encryptBeforeInitialKey s)
  keys : CtrNativeRun base (encryptBeforeInitialKey s) (roundKeyEvents .initial (encryptBeforeInitialKey s) 8)
    (encryptBeforeRounds s)
  control : CtrNativeRun base (encryptBeforeRounds s) (decodedEvents [initializeRound] (encryptBeforeRounds s))
    (prepareEncryptRounds s)
  resetPC : (encryptBitslice s 0#16 0x84#64).pc = CtrRoutine.encrypt.address base + 0x30#64
  keyPC : (encryptBeforeInitialKey s).pc = CtrRoutine.encrypt.address base + 0x34#64
  controlPC : (encryptBeforeRounds s).pc = CtrRoutine.encrypt.address base + 0x50#64
  indexZero : roundKeyOffset .initial (encryptBeforeInitialKey s) = 0#64
  keyAccess : RoundKeyAccess .initial (encryptBeforeInitialKey s)

private theorem prepare_encrypt_path (base : BitVec 64) (s : Arm64.State) (access : EncryptInitialAccess s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    EncryptInitialReplay base s := by
  let bits := encryptBitslice s 0#16 0x84#64
  have first := encrypt_bitslice_observed base s .forward pc live loaded access.reads access.dataWrite
  obtain ⟨_, _, key, data, _, bitsLive, bitsPC⟩ :=
    encrypt_bitslice_effect s 0#16 0x84#64 access.reads access.dataWrite
  have atIndex : bits.pc = CtrRoutine.encrypt.address base + 0x30#64 := by
    change (encryptBitslice s 0#16 0x84#64).pc = _
    rw [bitsPC, pc, BitVec.add_assoc]
    rfl
  let ready := runDecoded [initializeKeyIndex] bits
  obtain ⟨status, cursor, zero, readyData, readyKey⟩ := clear_key_index bits
  have active : ready.status = .Running := status.trans (bitsLive.trans live)
  have reset := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.1 atIndex
    (first.keeps_code loaded) active
  have front := first.append reset
  have keyPC : ready.pc = CtrRoutine.encrypt.address base + 0x34#64 := by
    change (runDecoded [initializeKeyIndex] bits).pc = _
    rw [cursor, atIndex, BitVec.add_assoc]
    rfl
  have dest : roundKeyStateBase .initial ready = blocksRegister s := readyData.trans data
  have source : roundKeyBase .initial ready = scheduleRegister s := readyKey.trans key
  have slots : RoundKeyAccess .initial ready := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      rw [dest]
      exact front.keeps_read _ _ (access.dataRead i)
    · intro i
      rw [source]
      exact front.keeps_read _ _ (access.firstKey i)
    · intro i
      rw [dest]
      exact (front.keeps_write _ _).trans (access.dataWrite i)
    · intro i j
      rw [source, dest]
      simpa [scheduleAt, planeAddress] using access.keyOutside 0 i j
  let keyed := applyRoundKey .initial ready 8
  have add := apply_round_key_observed base .initial ready 8 (by decide) keyPC active
    (front.keeps_code loaded) zero slots
  have beforeRound := front.append add
  obtain ⟨_, _, _, _, _, keyStatus, _, keyCursor⟩ := apply_round_key_effect .initial ready 8 (by decide) zero slots
  have atRound : keyed.pc = CtrRoutine.encrypt.address base + 0x50#64 := by
    rw [keyCursor, if_pos rfl, keyPC, BitVec.add_assoc]
    rfl
  have done : (runDecoded [initializeRound] keyed).status = .Running :=
    (set_round_index keyed).trans (keyStatus.trans active)
  have turn := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.2.1 atRound
    (beforeRound.keeps_code loaded) done
  refine ⟨first, reset, add, ?_, atIndex, keyPC, atRound, zero, slots⟩
  rw [prepared_state]
  exact turn

theorem prepare_encrypt_rounds_observed (base : BitVec 64) (s : Arm64.State) (access : EncryptInitialAccess s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (encryptPrepareEvents s) (prepareEncryptRounds s) := by
  have p := prepare_encrypt_path base s access pc live loaded
  exact ((p.transpose.append p.reset).append p.keys).append p.control

private theorem prepared_separation (s : Arm64.State) (ready : Arm64.State)
    (schedule : scheduleRegister ready = scheduleRegister s) (blocks : blocksRegister ready = blocksRegister s)
    (stack : ready.sp = s.sp) (disjoint : EncryptScheduleOutside s) : EncryptScheduleOutside ready := by
  intro r i j
  have key : scheduleAt ready r = scheduleAt s r := by rw [scheduleAt, scheduleAt, schedule]
  rw [key]
  have apart := disjoint r i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blocks]
    exact apart.data
  · rw [sboxStack, stack]
    exact apart.substitution
  · rw [sboxStack, stack]
    exact apart.saved
  · rw [mixStack, stack]
    exact apart.columns

theorem encrypt_body_observed (base : BitVec 64) (s : Arm64.State) (access : EncryptBodyAccess s)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (encryptBodyEvents s) (executeEncryptBody s) := by
  let ready := prepareEncryptRounds s
  let rounds := encryptRounds ready 10
  have prep := prepare_encrypt_rounds_observed base s access.initial pc live loaded
  obtain ⟨_, _, schedule, blocks, index, sp, status, cursor, _⟩ := prepare_encrypt_rounds s access.initial
  have atRounds : ready.pc = CtrRoutine.encrypt.address base + 0x54#64 := by
    change (prepareEncryptRounds s).pc = _
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  have apart := prepared_separation s ready schedule blocks sp access.disjoint
  have active : ready.status = .Running := status.trans live
  have processed := encrypt_rounds_observed base ready index access.rounds apart 10 (by decide) atRounds active
    (prep.keeps_code loaded)
  obtain ⟨_, _, roundBlocks, _, _, roundStatus, roundPC, _⟩ :=
    encrypt_rounds_effect ready index access.rounds apart 10 (by decide)
  have before := prep.append processed
  have atExit : rounds.pc = CtrRoutine.encrypt.address base + 0x7c#64 := by
    rw [roundPC, if_pos rfl, atRounds, BitVec.add_assoc]
    rfl
  have writes (i : Fin 8) : rounds.mem.canWrite (blocksRegister rounds + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [roundBlocks, blocks]
    exact (before.keeps_write _ _).trans (access.initial.dataWrite i)
  have finish := encrypt_bitslice_observed base rounds .inverse atExit (roundStatus.trans active)
    (before.keeps_code loaded) access.finalRead writes
  exact before.append finish

theorem encrypt4_native_observed (base : BitVec 64) (s : Arm64.State) (entry : EncryptFrameAccess s)
    (calls : EncryptBodyAccess (encrypt4BodyEntry s)) (pc : s.pc = CtrRoutine.encrypt.address base)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (encrypt4Events s) (executeEncrypt4 s) := by
  let ready := encrypt4BodyEntry s
  let out := executeEncryptBody ready
  obtain ⟨_, _, status, _, _, cursor⟩ := encrypt4_entry_effect s entry
  have origin : s.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 0 := pc.trans (BitVec.add_zero _).symm
  have active : ready.status = .Running := status.trans live
  have running : (runDecoded encryptEnterCode s).status = .Running := by rw [encrypt_entry_decoded]; exact active
  have prep := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.1 origin loaded running
  rw [encrypt_entry_decoded] at prep
  have atBody : ready.pc = CtrRoutine.encrypt.address base + 0x24#64 := cursor.trans (congrArg (· + 0x24#64) pc)
  have body := encrypt_body_observed base ready calls atBody active (prep.keeps_code loaded)
  have path := prep.append body
  have atReturn : out.pc = CtrRoutine.encrypt.address base + 0x88#64 := by
    rw [(encrypt_body_effect ready calls).2.2.2.2.2.1, atBody, BitVec.add_assoc]
    rfl
  have done : (runDecoded (restoreCode 96#64) out).status = .Running :=
    (encrypt4_execution_effect s entry calls).2.2.1.trans live
  have finish := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.2.2 atReturn
    (path.keeps_code loaded) done
  exact path.append finish

theorem encrypt4_native_replay (base : BitVec 64) (s : Arm64.State) (entry : EncryptFrameAccess s)
    (calls : EncryptBodyAccess (encrypt4BodyEntry s)) (pc : s.pc = CtrRoutine.encrypt.address base)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (executeEncrypt4 s) :=
  ⟨encrypt4Events s, encrypt4_native_observed base s entry calls pc live loaded⟩

private def encryptBodyPublicRegisters : List (BitVec 5) := [19#5, 20#5]

set_option maxRecDepth 8192 in
private theorem encrypt_prepare_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters encryptBodyPublicRegisters s t) (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64)
    (accessS : EncryptInitialAccess s) (accessT : EncryptInitialAccess t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    encryptPrepareEvents s = encryptPrepareEvents t ∧
      PublicRegisters encryptRoundPublicRegisters (prepareEncryptRounds s) (prepareEncryptRounds t) := by
  have pS := prepare_encrypt_path base s accessS pc liveS codeS
  have pT := prepare_encrypt_path base t accessT (same.pc.symm.trans pc) liveT codeT
  have transpose := encrypt_transpose_public_trace .forward (same.restrict (by decide +kernel)) pc liveS liveT
    codeS codeT accessS.reads accessT.reads accessS.dataWrite accessT.dataWrite
  let bitS := encryptBitslice s 0#16 0x84#64
  let bitT := encryptBitslice t 0#16 0x84#64
  obtain ⟨_, _, keyS, blockS, spS, _, _⟩ := encrypt_bitslice_effect s 0#16 0x84#64 accessS.reads accessS.dataWrite
  obtain ⟨_, _, keyT, blockT, spT, _, _⟩ := encrypt_bitslice_effect t 0#16 0x84#64 accessT.reads accessT.dataWrite
  have afterBits : PublicRegisters encryptBodyPublicRegisters bitS bitT := by
    refine ⟨pS.resetPC.trans pT.resetPC.symm, spS.trans (same.stack.trans spT.symm), ?_⟩
    intro r h
    simp only [encryptBodyPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact keyS.trans ((same.values 19#5 (by decide +kernel)).trans keyT.symm)
    · exact blockS.trans ((same.values 20#5 (by decide +kernel)).trans blockT.symm)
  have bitCodeS := pS.transpose.keeps_code codeS
  have bitCodeT := pT.transpose.keeps_code codeT
  have resetLiveS : (runDecoded [initializeKeyIndex] bitS).status = .Running := pS.reset.done_running
  have resetLiveT : (runDecoded [initializeKeyIndex] bitT).status = .Running := pT.reset.done_running
  have rS := replay_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.1 pS.resetPC bitCodeS resetLiveS
  have rT := replay_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.1 pT.resetPC bitCodeT resetLiveT
  obtain ⟨reset, keyPublic⟩ := replay_public_after_transfer (outputs := RoundKeySite.initial.publicRegisters)
    rS rT afterBits (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have keyCodeS := pS.reset.keeps_code bitCodeS
  have keyCodeT := pT.reset.keeps_code bitCodeT
  obtain ⟨keys, keyed⟩ := round_key_public_trace .initial 8 (by decide) keyPublic pS.keyPC pS.reset.done_running
    pT.reset.done_running keyCodeS keyCodeT pS.indexZero pT.indexZero pS.keyAccess pT.keyAccess
  have next (u : Arm64.State) : prepareEncryptRounds u = runDecoded [initializeRound] (encryptBeforeRounds u) := prepared_state u
  have controlLiveS : (runDecoded [initializeRound] (encryptBeforeRounds s)).status = .Running := by
    rw [← next]
    exact pS.control.done_running
  have controlLiveT : (runDecoded [initializeRound] (encryptBeforeRounds t)).status = .Running := by
    rw [← next]
    exact pT.control.done_running
  have cS := replay_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.2.1 pS.controlPC
    (pS.keys.keeps_code keyCodeS) controlLiveS
  have cT := replay_observed_fragment (routine := .encrypt) encrypt_replay_bound.2.2.1 pT.controlPC
    (pT.keys.keeps_code keyCodeT) controlLiveT
  obtain ⟨control, ready⟩ := replay_public_after_transfer (outputs := encryptRoundPublicRegisters)
    cS cT keyed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [next s, next t]
  exact ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append transpose reset) keys) control, ready⟩

set_option maxRecDepth 8192 in
private theorem encrypt_body_public {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters encryptBodyPublicRegisters s t) (pc : s.pc = CtrRoutine.encrypt.address base + 0x24#64)
    (accessS : EncryptBodyAccess s) (accessT : EncryptBodyAccess t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : encryptBodyEvents s = encryptBodyEvents t := by
  let readyS := prepareEncryptRounds s
  let readyT := prepareEncryptRounds t
  let roundsS := encryptRounds readyS 10
  let roundsT := encryptRounds readyT 10
  obtain ⟨head, start⟩ := encrypt_prepare_public same pc accessS.initial accessT.initial liveS liveT codeS codeT
  have prepS := prepare_encrypt_rounds_observed base s accessS.initial pc liveS codeS
  have prepT := prepare_encrypt_rounds_observed base t accessT.initial (same.pc.symm.trans pc) liveT codeT
  obtain ⟨_, _, scheduleS, blocksS, indexS, spS, _, cursorS, _⟩ := prepare_encrypt_rounds s accessS.initial
  obtain ⟨_, _, scheduleT, blocksT, indexT, spT, _, _, _⟩ := prepare_encrypt_rounds t accessT.initial
  have loopPC : readyS.pc = CtrRoutine.encrypt.address base + 0x54#64 := by
    rw [cursorS, pc, BitVec.add_assoc]; rfl
  have apartS := prepared_separation s readyS scheduleS blocksS spS accessS.disjoint
  have apartT := prepared_separation t readyT scheduleT blocksT spT accessT.disjoint
  have loopCodeS := prepS.keeps_code codeS
  have loopCodeT := prepT.keeps_code codeT
  obtain ⟨middle, beforeExit⟩ := encrypt_rounds_public_trace 10 (by decide) start loopPC indexS indexT accessS.rounds
    accessT.rounds apartS apartT prepS.done_running prepT.done_running loopCodeS loopCodeT
  have loopS := encrypt_rounds_observed base readyS indexS accessS.rounds apartS 10 (by decide) loopPC prepS.done_running loopCodeS
  have loopT := encrypt_rounds_observed base readyT indexT accessT.rounds apartT 10 (by decide)
    (start.pc.symm.trans loopPC) prepT.done_running loopCodeT
  obtain ⟨_, _, dataS, _, _, _, lastPC, _⟩ := encrypt_rounds_effect readyS indexS accessS.rounds apartS 10 (by decide)
  obtain ⟨_, _, dataT, _, _, _, _, _⟩ := encrypt_rounds_effect readyT indexT accessT.rounds apartT 10 (by decide)
  have atExit : roundsS.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 EncryptTransposeSite.inverse.offset := by
    rw [lastPC, if_pos rfl, loopPC, BitVec.add_assoc]; rfl
  have allowedS (i : Fin 8) : roundsS.mem.canWrite (blocksRegister roundsS + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [dataS, blocksS, (prepS.append loopS).keeps_write]; exact accessS.initial.dataWrite i
  have allowedT (i : Fin 8) : roundsT.mem.canWrite (blocksRegister roundsT + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [dataT, blocksT, (prepT.append loopT).keeps_write]; exact accessT.initial.dataWrite i
  have tail := encrypt_transpose_public_trace .inverse (beforeExit.restrict (by decide +kernel)) atExit loopS.done_running loopT.done_running
    (loopS.keeps_code loopCodeS) (loopT.keeps_code loopCodeT) accessS.finalRead accessT.finalRead allowedS allowedT
  exact congrArg₂ List.append (congrArg₂ List.append head middle) tail

set_option maxRecDepth 8192 in
private theorem encrypt_enter_public {s t : Arm64.State} (same : PublicRegisters [0#5, 1#5, 30#5] s t)
    (frameS : EncryptFrameAccess s) (frameT : EncryptFrameAccess t) :
    decodedEvents encryptEnterCode s = decodedEvents encryptEnterCode t ∧
      PublicRegisters encryptBodyPublicRegisters (encrypt4BodyEntry s) (encrypt4BodyEntry t) := by
  have start : frameEnterEvents s.pc s.sp 96#64 = frameEnterEvents t.pc t.sp 96#64 := by rw [same.pc, same.stack]
  let left := enteredState s 96#64
  let right := enteredState t 96#64
  have pc : left.pc = right.pc := congrArg (· + 28#64) same.pc
  have sp : left.sp = right.sp := congrArg (· - 96#64) same.stack
  have args : decodedEvents encryptSetup left = decodedEvents encryptSetup right := by
    change ([⟨left.pc, left.pc + 4#64, left.sp, left.sp, []⟩,
      ⟨left.pc + 4#64, left.pc + 4#64 + 4#64, left.sp, left.sp, []⟩] : List InstructionObservation) =
      [⟨right.pc, right.pc + 4#64, right.sp, right.sp, []⟩,
       ⟨right.pc + 4#64, right.pc + 4#64 + 4#64, right.sp, right.sp, []⟩]
    rw [pc, sp]
  have beginS := save_code_events s 96#64 frameS.aligned frameS.frameAligned frameS.savedWrite
  have beginT := save_code_events t 96#64 frameT.aligned frameT.frameAligned frameT.savedWrite
  have saveS := enter_code s 96#64 frameS.aligned frameS.frameAligned frameS.savedWrite
  have saveT := enter_code t 96#64 frameT.aligned frameT.frameAligned frameT.savedWrite
  obtain ⟨_, stackS, _, keyS, dataS, cursorS⟩ := encrypt4_entry_effect s frameS
  obtain ⟨_, stackT, _, keyT, dataT, cursorT⟩ := encrypt4_entry_effect t frameT
  refine ⟨?_, ⟨cursorS.trans ((congrArg (· + 36#64) same.pc).trans cursorT.symm), stackS.trans (sp.trans stackT.symm), ?_⟩⟩
  · simp only [encryptEnterCode, decodedEvents_append, beginS, beginT, saveS, saveT]
    exact congrArg₂ List.append start args
  · intro r member
    simp only [encryptBodyPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact keyS.trans ((same.values 0#5 (by decide)).trans keyT.symm)
    · exact dataS.trans ((same.values 1#5 (by decide)).trans dataT.symm)

set_option maxRecDepth 8192 in
private theorem encrypt_return_trace {base : BitVec 64} (s : Arm64.State) (frame : EncryptFrameAccess s)
    (access : EncryptBodyAccess (encrypt4BodyEntry s)) {events : List InstructionObservation}
    (path : CtrNativeRun base s events (executeEncryptBody (encrypt4BodyEntry s))) :
    let done := executeEncryptBody (encrypt4BodyEntry s)
    decodedEvents (restoreCode 96#64) done = frameReturnEvents done.pc (encrypt4Frame s) 96#64 (s.readReg64 .lr) := by
  dsimp only
  let prepared := encrypt4BodyEntry s
  let done := executeEncryptBody prepared
  have stack : done.sp = encrypt4Frame s := (encrypt_body_effect prepared access).2.2.2.1.trans (encrypt4_entry_effect s frame).2.1
  have aligned : done.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [stack, frame.frameAligned]
    decide
  have reads (i : Fin 12) : done.mem.canRead (done.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [stack]
    exact path.keeps_read _ _ (frame.savedRead i)
  have retPC := (encrypt4_execution_effect s frame access).2.2.2.1
  change (runDecoded (restoreCode 96#64) done).pc = _ at retPC
  rw [return_code done 96#64 aligned reads] at retPC
  change done.mem.read64 (done.sp + 8#64) = s.readReg64 .lr at retPC
  rw [restore_code_events done 96#64 aligned reads, retPC, stack]

set_option maxRecDepth 8192 in
theorem encrypt4_public_trace {base : BitVec 64} {s t : Arm64.State}
    (same : PublicRegisters [0#5, 1#5, 30#5] s t) (pc : s.pc = CtrRoutine.encrypt.address base)
    (frameS : EncryptFrameAccess s) (frameT : EncryptFrameAccess t)
    (accessS : EncryptBodyAccess (encrypt4BodyEntry s)) (accessT : EncryptBodyAccess (encrypt4BodyEntry t))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) : encrypt4Events s = encrypt4Events t := by
  obtain ⟨head, entryPublic⟩ := encrypt_enter_public same frameS frameT
  obtain ⟨_, topS, statusS, _, _, cursorS⟩ := encrypt4_entry_effect s frameS
  obtain ⟨_, topT, statusT, _, _, cursorT⟩ := encrypt4_entry_effect t frameT
  have origin := pc.trans (BitVec.add_zero _).symm
  have runningS : (runDecoded encryptEnterCode s).status = .Running := by rw [encrypt_entry_decoded, statusS]; exact liveS
  have runningT : (runDecoded encryptEnterCode t).status = .Running := by rw [encrypt_entry_decoded, statusT]; exact liveT
  have frontS := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.1 origin codeS runningS
  have frontT := native_observed_fragment (routine := .encrypt) encrypt_replay_bound.1 (same.pc.symm.trans origin) codeT runningT
  rw [encrypt_entry_decoded] at frontS frontT
  have atBodyS : (encrypt4BodyEntry s).pc = CtrRoutine.encrypt.address base + 0x24#64 := cursorS.trans (congrArg (· + 36#64) pc)
  have atBodyT : (encrypt4BodyEntry t).pc = CtrRoutine.encrypt.address base + 0x24#64 := entryPublic.pc.symm.trans atBodyS
  have bodyCodeS := frontS.keeps_code codeS
  have bodyCodeT := frontT.keeps_code codeT
  have middle := encrypt_body_public entryPublic atBodyS accessS accessT frontS.done_running frontT.done_running bodyCodeS bodyCodeT
  have bodyS := encrypt_body_observed base _ accessS atBodyS frontS.done_running bodyCodeS
  have bodyT := encrypt_body_observed base _ accessT atBodyT frontT.done_running bodyCodeT
  have tailS := encrypt_return_trace s frameS accessS (frontS.append bodyS)
  have tailT := encrypt_return_trace t frameT accessT (frontT.append bodyT)
  have samePC : (executeEncryptBody (encrypt4BodyEntry s)).pc = (executeEncryptBody (encrypt4BodyEntry t)).pc :=
    (encrypt_body_effect _ accessS).2.2.2.2.2.1.trans
      ((congrArg (· + 100#64) entryPublic.pc).trans (encrypt_body_effect _ accessT).2.2.2.2.2.1.symm)
  have sameSP : encrypt4Frame s = encrypt4Frame t := topS.symm.trans (entryPublic.stack.trans topT)
  have tail := tailS.trans ((by rw [samePC, sameSP, show s.readReg64 .lr = t.readReg64 .lr from same.values 30#5 (by decide)] :
    frameReturnEvents (executeEncryptBody (encrypt4BodyEntry s)).pc (encrypt4Frame s) 96#64 (s.readReg64 .lr) =
    frameReturnEvents (executeEncryptBody (encrypt4BodyEntry t)).pc (encrypt4Frame t) 96#64 (t.readReg64 .lr)).trans tailT.symm)
  exact congrArg₂ List.append (congrArg₂ List.append head middle) tail

end Crypto.AES128CTR.ARM64
