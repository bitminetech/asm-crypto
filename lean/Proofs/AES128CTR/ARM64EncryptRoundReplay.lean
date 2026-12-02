import Proofs.AES128CTR.ARM64EncryptRounds
import Proofs.AES128CTR.ARM64SboxNative
import Proofs.AES128CTR.ARM64MixReplay

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append stepEvents nextEvent)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 8192 in
theorem encrypt_round_replay_bound :
    checkStraightLine (routineImage encrypt4Instructions) 0x54 [sboxCallSetup] = true ∧
    checkStraightLine (routineImage encrypt4Instructions) 0x5c mixCallSetup = true ∧
    checkStraightLine (routineImage encrypt4Instructions) 0x70 encryptRoundControl = true := by
  decide +kernel

private theorem sbox_call_decoded (s : Arm64.State) :
    encryptRoundSboxEntry s = execute (.bl 0x398#64) (runDecoded [sboxCallSetup] s) := rfl

private theorem mix_call_decoded (s : Arm64.State) :
    encryptRoundMixEntry s = execute (.bl 0x9a4#64)
      (runDecoded mixCallSetup (executeSbox (encryptRoundSboxEntry s))) := by
  unfold encryptRoundMixEntry
  rw [run_append]
  rfl

attribute [local irreducible] runDecoded executeSbox executeMix encryptRoundSboxEntry encryptRoundMixEntry

private def sboxSetupEvents (s : Arm64.State) : List InstructionObservation :=
  decodedEvents [sboxCallSetup] s ++ [instructionObservation encryptSboxCall (runDecoded [sboxCallSetup] s)]

private def mixSetupEvents (s : Arm64.State) : List InstructionObservation :=
  let prepared := executeSbox (encryptRoundSboxEntry s)
  decodedEvents mixCallSetup prepared ++ [instructionObservation encryptMixCall (runDecoded mixCallSetup prepared)]

def encryptRoundEvents (s : Arm64.State) : List InstructionObservation :=
  (((sboxSetupEvents s ++ sboxEvents (encryptRoundSboxEntry s)) ++ mixSetupEvents s) ++
    mixEvents (encryptRoundMixEntry s)) ++ decodedEvents encryptRoundControl (executeMix (encryptRoundMixEntry s))

def encryptRoundsEvents (s : Arm64.State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => encryptRoundsEvents s n ++ encryptRoundEvents (encryptRounds s n)

def encryptRoundBudget : Nat := 2 + sboxBudget + 5 + 357 + 3

theorem encrypt_round_event_bound (s : Arm64.State) : (encryptRoundEvents s).length ≤ encryptRoundBudget := by
  simp only [encryptRoundEvents, sboxSetupEvents, mixSetupEvents, List.length_append, List.length_singleton, decodedEvents_length,
    sbox_event_count]
  exact Nat.add_le_add_right (Nat.add_le_add_left (mix_event_bound (encryptRoundMixEntry s)) _) 3

theorem encrypt_rounds_event_bound (s : Arm64.State) (n : Nat) : (encryptRoundsEvents s n).length ≤ n * encryptRoundBudget := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [encryptRoundsEvents, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add ih (encrypt_round_event_bound _)

theorem encrypt_sbox_entry_observed (base : BitVec 64) (s : Arm64.State)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    let out := encryptRoundSboxEntry s
    CtrNativeRun base s (sboxSetupEvents s) out ∧
      out.pc = CtrRoutine.sbox.address base ∧ out.status = .Running := by
  let ready := runDecoded [sboxCallSetup] s
  obtain ⟨_, _, _, _, _, _, active, cursor⟩ := sbox_prepare s
  have readyLive : ready.status = .Running := active.trans live
  have setup := native_observed_fragment (routine := .encrypt) encrypt_round_replay_bound.1 pc loaded readyLive
  have atCall : ready.pc = CtrRoutine.encrypt.address base + 0x58#64 := by
    rw [cursor, pc, BitVec.add_assoc]
    rfl
  obtain ⟨call, address, _, _⟩ := native_call (caller := .encrypt) (callee := .sbox) (site := 0x58)
    (d := 0x398#64) atCall (by decide) (setup.keeps_code loaded) readyLive (by decide +kernel) (by decide +kernel)
  rw [sbox_call_decoded]
  have active := (encrypt_sbox_call_effect s).2.2.2.2.2.2.1.trans live
  rw [sbox_call_decoded] at active
  exact ⟨setup.append call, address, active⟩

private theorem encrypt_mix_entry_replay (base : BitVec 64) (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (access : EncryptRoundAccess s round)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base (executeSbox (encryptRoundSboxEntry s)).mem) :
    let out := encryptRoundMixEntry s
    CtrNativeRun base (executeSbox (encryptRoundSboxEntry s)) (mixSetupEvents s) out ∧
      out.pc = CtrRoutine.mix.address base ∧ out.status = .Running := by
  let entry := encryptRoundSboxEntry s
  let sub := executeSbox entry
  let ready := runDecoded mixCallSetup sub
  obtain ⟨_, _, _, count, _, _, enterStatus, link, _⟩ := encrypt_sbox_call_effect s
  obtain ⟨_, _, subStatus, subPC, _⟩ := sbox_execution_effect entry access.subBytes
  have atSetup : sub.pc = CtrRoutine.encrypt.address base + 0x5c#64 := by
    rw [subPC, link, pc, BitVec.add_assoc]
    rfl
  have spanned : roundRegister sub = BitVec.ofNat 64 (round.val + 1) :=
    ((sbox_register_frame entry access.subBytes).regs 21 (by decide)).trans (count.trans index)
  obtain ⟨_, _, _, _, _, _, _, _, status, cursor⟩ := mix_prepare sub round spanned
  have running : ready.status = .Running := status.trans (subStatus.trans (enterStatus.trans live))
  have setup := native_observed_fragment (routine := .encrypt) encrypt_round_replay_bound.2.1 atSetup loaded running
  have atCall : ready.pc = CtrRoutine.encrypt.address base + 0x6c#64 := by
    rw [cursor, atSetup, BitVec.add_assoc]
    rfl
  obtain ⟨call, address, _, _⟩ := native_call (caller := .encrypt) (callee := .mix) (site := 0x6c)
    (d := 0x9a4#64) atCall (by decide) (setup.keeps_code loaded) running (by decide +kernel) (by decide +kernel)
  have active := (encrypt_mix_call_effect s round index access).2.2.2.2.2.2.2.2.1.trans live
  rw [mix_call_decoded] at active ⊢
  exact ⟨setup.append call, address, active⟩

private structure EncryptRoundReplay (base : BitVec 64) (s : Arm64.State) : Prop where
  sboxCall : CtrNativeRun base s (sboxSetupEvents s) (encryptRoundSboxEntry s)
  sbox : CtrNativeRun base (encryptRoundSboxEntry s) (sboxEvents (encryptRoundSboxEntry s))
    (executeSbox (encryptRoundSboxEntry s))
  mixCall : CtrNativeRun base (executeSbox (encryptRoundSboxEntry s)) (mixSetupEvents s) (encryptRoundMixEntry s)
  mix : CtrNativeRun base (encryptRoundMixEntry s) (mixEvents (encryptRoundMixEntry s)) (executeMix (encryptRoundMixEntry s))
  sboxPC : (encryptRoundSboxEntry s).pc = CtrRoutine.sbox.address base
  mixPC : (encryptRoundMixEntry s).pc = CtrRoutine.mix.address base
  controlPC : (executeMix (encryptRoundMixEntry s)).pc = CtrRoutine.encrypt.address base + 0x70#64

private theorem encrypt_round_path (base : BitVec 64) (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (access : EncryptRoundAccess s round)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    EncryptRoundReplay base s := by
  let sbox := encryptRoundSboxEntry s
  let mix := encryptRoundMixEntry s
  let out := executeMix mix
  obtain ⟨entry, sboxPC, sboxLive⟩ := encrypt_sbox_entry_observed base s pc live loaded
  have sub := sbox_native_observed base sbox access.subBytes sboxPC sboxLive (entry.keeps_code loaded)
  have before := entry.append sub
  obtain ⟨call, mixPC, mixLive⟩ := encrypt_mix_entry_replay base s round index access
    pc live (before.keeps_code loaded)
  have invoked := before.append call
  have mixed := mix_native_observed base mix access.mix mixPC mixLive (invoked.keeps_code loaded)
  obtain ⟨_, _, _, _, _, _, _, _, _, link, _⟩ := encrypt_mix_call_effect s round index access
  obtain ⟨_, _, _, ret, _⟩ := mix_execution_effect mix access.mix
  have atControl : out.pc = CtrRoutine.encrypt.address base + 0x70#64 := by
    rw [ret, link, pc, BitVec.add_assoc]
    rfl
  exact ⟨entry, sub, call, mixed, sboxPC, mixPC, atControl⟩

theorem encrypt_round_observed (base : BitVec 64) (s : Arm64.State) (round : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (round.val + 1)) (access : EncryptRoundAccess s round)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) : CtrNativeRun base s (encryptRoundEvents s) (executeEncryptRound s) := by
  have p := encrypt_round_path base s round index access pc live loaded
  have proceeded := ((p.sboxCall.append p.sbox).append p.mixCall).append p.mix
  have final : (runDecoded encryptRoundControl (executeMix (encryptRoundMixEntry s))).status = .Running :=
    (encrypt_round_effect s round index access).2.2.2.2.2.1.trans live
  have control := native_observed_fragment (routine := .encrypt) encrypt_round_replay_bound.2.2 p.controlPC
    (proceeded.keeps_code loaded) final
  exact proceeded.append control

theorem encrypt_rounds_observed (base : BitVec 64) (s : Arm64.State) (init : roundRegister s = 1#64)
    (access : ∀ r : Fin 10, EncryptRoundAccess (encryptRounds s r.val) r)
    (disjoint : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    CtrNativeRun base s (encryptRoundsEvents s count) (encryptRounds s count) := by
  induction count with
  | zero => exact .nil _ live
  | succ n ih =>
    let i : Fin 10 := ⟨n, by omega⟩
    let prior := encryptRounds s n
    have front := ih (by omega)
    obtain ⟨_, _, _, index, _, status, cursor, _⟩ := encrypt_rounds_effect s init access disjoint n (by omega)
    have atLoop : prior.pc = CtrRoutine.encrypt.address base + 0x54#64 := by
      rw [cursor, if_neg (by omega : n ≠ 10)]
      exact pc
    have back := encrypt_round_observed base prior i index (access i) atLoop
      (status.trans live) (front.keeps_code loaded)
    exact front.append back

theorem encrypt_rounds_replay (base : BitVec 64) (s : Arm64.State) (init : roundRegister s = 1#64)
    (access : ∀ r : Fin 10, EncryptRoundAccess (encryptRounds s r.val) r)
    (disjoint : EncryptScheduleOutside s) (count : Nat) (bound : count ≤ 10)
    (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64) (live : s.status = .Running)
    (loaded : CtrCodeLoaded base s.mem) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (encryptRounds s count) :=
  ⟨encryptRoundsEvents s count, encrypt_rounds_observed base s init access disjoint count bound pc live loaded⟩

def encryptRoundPublicRegisters : List (BitVec 5) := [19#5, 20#5, 21#5]

private theorem sbox_setup_public {s t : Arm64.State} (same : PublicRegisters encryptRoundPublicRegisters s t) :
    sboxSetupEvents s = sboxSetupEvents t ∧ PublicRegisters [0#5, 30#5] (encryptRoundSboxEntry s) (encryptRoundSboxEntry t) := by
  obtain ⟨_, _, _, _, _, stackS, _, pcS⟩ := sbox_prepare s
  obtain ⟨_, _, _, _, _, stackT, _, pcT⟩ := sbox_prepare t
  obtain ⟨dataS, _, _, _, _, spS, _, linkS, atS⟩ := encrypt_sbox_call_effect s
  obtain ⟨dataT, _, _, _, _, spT, _, linkT, atT⟩ := encrypt_sbox_call_effect t
  have head : decodedEvents [sboxCallSetup] s = decodedEvents [sboxCallSetup] t := by
    change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
      [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩]
    rw [same.pc, same.stack]
  have call := call_observation_public 0x398#64 (pcS.trans ((congrArg (· + 4#64) same.pc).trans pcT.symm))
    (stackS.trans (same.stack.trans stackT.symm))
  refine ⟨congrArg₂ List.append head (congrArg (fun event => [event]) call),
    ⟨atS.trans ((congrArg (· + 0x39c#64) same.pc).trans atT.symm), spS.trans (same.stack.trans spT.symm), ?_⟩⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact dataS.trans ((same.values 20#5 (by decide +kernel)).trans dataT.symm)
  · exact linkS.trans ((congrArg (· + 8#64) same.pc).trans linkT.symm)

private theorem after_sbox_public {s t : Arm64.State} (r : Fin 10)
    (same : PublicRegisters encryptRoundPublicRegisters s t)
    (left : EncryptRoundAccess s r) (right : EncryptRoundAccess t r) :
    PublicRegisters encryptRoundPublicRegisters (executeSbox (encryptRoundSboxEntry s)) (executeSbox (encryptRoundSboxEntry t)) := by
  obtain ⟨_, scheduleS, blockS, indexS, _, spS, _, linkS, atS⟩ := encrypt_sbox_call_effect s
  obtain ⟨_, scheduleT, blockT, indexT, _, spT, _, linkT, atT⟩ := encrypt_sbox_call_effect t
  obtain ⟨_, stackS, _, pcS, _⟩ := sbox_execution_effect (encryptRoundSboxEntry s) left.subBytes
  obtain ⟨_, stackT, _, pcT, _⟩ := sbox_execution_effect (encryptRoundSboxEntry t) right.subBytes
  have frameS := sbox_register_frame (encryptRoundSboxEntry s) left.subBytes
  have frameT := sbox_register_frame (encryptRoundSboxEntry t) right.subBytes
  have registers : PublicRegisters encryptRoundPublicRegisters (encryptRoundSboxEntry s) (encryptRoundSboxEntry t) := by
    refine ⟨?_, spS.trans (same.stack.trans spT.symm), ?_⟩
    · exact atS.trans ((congrArg (· + 0x39c#64) same.pc).trans atT.symm)
    · intro q h
      simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact scheduleS.trans ((same.values 19#5 (by decide +kernel)).trans scheduleT.symm)
      · exact blockS.trans ((same.values 20#5 (by decide +kernel)).trans blockT.symm)
      · exact indexS.trans ((same.values 21#5 (by decide +kernel)).trans indexT.symm)
  refine ⟨pcS.trans (linkS.trans ((congrArg (· + 8#64) same.pc).trans (pcT.trans linkT).symm)),
    stackS.trans (registers.stack.trans stackT.symm), ?_⟩
  intro q member
  have values := registers.values q member
  simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (frameS.regs 19 (by decide)).trans (values.trans (frameT.regs 19 (by decide)).symm)
  · exact (frameS.regs 20 (by decide)).trans (values.trans (frameT.regs 20 (by decide)).symm)
  · exact (frameS.regs 21 (by decide)).trans (values.trans (frameT.regs 21 (by decide)).symm)

private theorem mix_setup_events (s : Arm64.State) :
    decodedEvents mixCallSetup s = stepEvents s.pc s.sp [[], [], [], []] := by
  rfl

private theorem encrypt_mix_mode_register (s : Arm64.State) (r : Fin 10)
    (index : roundRegister s = BitVec.ofNat 64 (r.val + 1)) (access : EncryptRoundAccess s r) :
    (encryptRoundMixEntry s).readReg64 .x2 = if r.val = 9 then 0#64 else 1#64 := by
  let entry := encryptRoundSboxEntry s
  let substituted := executeSbox entry
  have before : roundRegister entry = roundRegister s := (encrypt_sbox_call_effect s).2.2.2.1
  have still : roundRegister substituted = BitVec.ofNat 64 (r.val + 1) :=
    ((sbox_register_frame entry access.subBytes).regs 21 (by decide)).trans (before.trans index)
  rw [mix_call_decoded]
  exact (mix_prepare substituted r still).2.2.1

set_option maxRecDepth 8192 in
private theorem mix_setup_public {s t : Arm64.State} (r : Fin 10)
    (same : PublicRegisters encryptRoundPublicRegisters s t)
    (indexS : roundRegister s = BitVec.ofNat 64 (r.val + 1)) (indexT : roundRegister t = BitVec.ofNat 64 (r.val + 1))
    (accessS : EncryptRoundAccess s r) (accessT : EncryptRoundAccess t r) :
    mixSetupEvents s = mixSetupEvents t ∧ PublicRegisters mixPublicRegisters (encryptRoundMixEntry s) (encryptRoundMixEntry t) ∧
      PublicRegisters encryptRoundPublicRegisters (encryptRoundMixEntry s) (encryptRoundMixEntry t) := by
  let subS := executeSbox (encryptRoundSboxEntry s)
  let subT := executeSbox (encryptRoundSboxEntry t)
  have after := after_sbox_public r same accessS accessT
  have left := encrypt_mix_call_effect s r indexS accessS
  have right := encrypt_mix_call_effect t r indexT accessT
  obtain ⟨dataS, keyS, _, scheduleS, blocksS, roundS, _, spS, _, linkS, pcS⟩ := left
  obtain ⟨dataT, keyT, _, scheduleT, blocksT, roundT, _, spT, _, linkT, pcT⟩ := right
  have leftSub : roundRegister subS = BitVec.ofNat 64 (r.val + 1) :=
    ((sbox_register_frame _ accessS.subBytes).regs 21 (by decide)).trans ((encrypt_sbox_call_effect s).2.2.2.1.trans indexS)
  have rightSub : roundRegister subT = BitVec.ofNat 64 (r.val + 1) :=
    ((sbox_register_frame _ accessT.subBytes).regs 21 (by decide)).trans ((encrypt_sbox_call_effect t).2.2.2.1.trans indexT)
  obtain ⟨_, _, _, _, _, _, _, spBeforeS, _, pcBeforeS⟩ := mix_prepare subS r leftSub
  obtain ⟨_, _, _, _, _, _, _, spBeforeT, _, pcBeforeT⟩ := mix_prepare subT r rightSub
  have call := call_observation_public 0x9a4#64 (pcBeforeS.trans ((congrArg (· + 16#64) after.pc).trans pcBeforeT.symm))
    (spBeforeS.trans (after.stack.trans spBeforeT.symm))
  have accessTrace : decodedEvents mixCallSetup subS = decodedEvents mixCallSetup subT := by
    rw [mix_setup_events, mix_setup_events, after.pc, after.stack]
  have pc := pcS.trans ((congrArg (· + 0x9bc#64) same.pc).trans pcT.symm)
  have sp := spS.trans (same.stack.trans spT.symm)
  refine ⟨congrArg₂ List.append accessTrace (congrArg (fun event => [event]) call), ⟨pc, sp, ?_⟩, ⟨pc, sp, ?_⟩⟩
  · intro q member
    simp only [mixPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact dataS.trans ((same.values 20#5 (by decide +kernel)).trans dataT.symm)
    · exact keyS.trans ((congrArg (· + BitVec.ofNat 64 (64 * (r.val + 1))) (same.values 19#5 (by decide +kernel))).trans keyT.symm)
    · exact (encrypt_mix_mode_register s r indexS accessS).trans (encrypt_mix_mode_register t r indexT accessT).symm
    · exact linkS.trans ((congrArg (· + 28#64) same.pc).trans linkT.symm)
  · intro q member
    simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact scheduleS.trans ((same.values 19#5 (by decide +kernel)).trans scheduleT.symm)
    · exact blocksS.trans ((same.values 20#5 (by decide +kernel)).trans blocksT.symm)
    · exact roundS.trans ((same.values 21#5 (by decide +kernel)).trans roundT.symm)

private theorem replay_running_after {base : BitVec 64} {s t : Arm64.State} {events : List InstructionObservation}
    (r : CtrNativeRun base s events t) : t.status = .Running := by
  induction r <;> assumption

set_option maxRecDepth 8192 in
theorem encrypt_round_public_trace {base : BitVec 64} {s t : Arm64.State} (r : Fin 10)
    (same : PublicRegisters encryptRoundPublicRegisters s t) (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64)
    (accessS : EncryptRoundAccess s r) (accessT : EncryptRoundAccess t r)
    (indexS : roundRegister s = BitVec.ofNat 64 (r.val + 1)) (indexT : roundRegister t = BitVec.ofNat 64 (r.val + 1))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    encryptRoundEvents s = encryptRoundEvents t ∧ PublicRegisters encryptRoundPublicRegisters (executeEncryptRound s) (executeEncryptRound t) := by
  have left := encrypt_round_path base s r indexS accessS pc liveS codeS
  have right := encrypt_round_path base t r indexT accessT (same.pc.symm.trans pc) liveT codeT
  obtain ⟨front, sboxPublic⟩ := sbox_setup_public same
  have substS := left.sboxCall.keeps_code codeS
  have substT := right.sboxCall.keeps_code codeT
  have sbox := sbox_public_trace base _ _ accessS.subBytes accessT.subBytes sboxPublic left.sboxPC
    (replay_running_after left.sboxCall) (replay_running_after right.sboxCall) substS substT
  obtain ⟨call, mixPublic, retained⟩ := mix_setup_public r same indexS indexT accessS accessT
  have mixCodeS := left.mixCall.keeps_code (left.sbox.keeps_code substS)
  have mixCodeT := right.mixCall.keeps_code (right.sbox.keeps_code substT)
  have mix := mix_public_trace mixPublic left.mixPC accessS.mix accessT.mix
    (replay_running_after left.mixCall) (replay_running_after right.mixCall) mixCodeS mixCodeT
  let mixS := encryptRoundMixEntry s
  let mixT := encryptRoundMixEntry t
  let outS := executeMix mixS
  let outT := executeMix mixT
  have frameS := mix_register_frame mixS
  have frameT := mix_register_frame mixT
  have stable : PublicRegisters encryptRoundPublicRegisters outS outT := by
    refine ⟨left.controlPC.trans right.controlPC.symm,
      (mix_execution_effect mixS accessS.mix).2.1.trans
        (retained.stack.trans (mix_execution_effect mixT accessT.mix).2.1.symm), ?_⟩
    intro q member
    have kept := retained.values q member
    simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (frameS.regs 19 (by decide)).trans (kept.trans (frameT.regs 19 (by decide)).symm)
    · exact (frameS.regs 20 (by decide)).trans (kept.trans (frameT.regs 20 (by decide)).symm)
    · exact (frameS.regs 21 (by decide)).trans (kept.trans (frameT.regs 21 (by decide)).symm)
  have finishS : (runDecoded encryptRoundControl outS).status = .Running :=
    (encrypt_round_effect s r indexS accessS).2.2.2.2.2.1.trans liveS
  have finishT : (runDecoded encryptRoundControl outT).status = .Running :=
    (encrypt_round_effect t r indexT accessT).2.2.2.2.2.1.trans liveT
  obtain ⟨tail, output⟩ := observed_fragment_public (routine := .encrypt) encrypt_round_replay_bound.2.2
    (by decide +kernel) (by decide +kernel) stable left.controlPC (left.mix.keeps_code mixCodeS)
    (right.mix.keeps_code mixCodeT) finishS finishT
  exact ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append front sbox) call) mix) tail, output⟩

set_option maxRecDepth 8192 in
theorem encrypt_rounds_public_trace {base : BitVec 64} {s t : Arm64.State} (count : Nat) (bound : count ≤ 10)
    (same : PublicRegisters encryptRoundPublicRegisters s t) (pc : s.pc = CtrRoutine.encrypt.address base + 0x54#64)
    (initS : roundRegister s = 1#64) (initT : roundRegister t = 1#64)
    (accessS : ∀ r : Fin 10, EncryptRoundAccess (encryptRounds s r.val) r)
    (accessT : ∀ r : Fin 10, EncryptRoundAccess (encryptRounds t r.val) r)
    (outsideS : EncryptScheduleOutside s) (outsideT : EncryptScheduleOutside t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem) :
    encryptRoundsEvents s count = encryptRoundsEvents t count ∧
      PublicRegisters encryptRoundPublicRegisters (encryptRounds s count) (encryptRounds t count) := by
  induction count with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    let i : Fin 10 := ⟨n, by omega⟩
    let prior := encryptRounds s n
    obtain ⟨head, next⟩ := ih (by omega)
    have frontS := encrypt_rounds_observed base s initS accessS outsideS n (by omega) pc liveS codeS
    have frontT := encrypt_rounds_observed base t initT accessT outsideT n (by omega) (same.pc.symm.trans pc) liveT codeT
    obtain ⟨_, _, _, indexS, _, _, cursorS, _⟩ := encrypt_rounds_effect s initS accessS outsideS n (by omega)
    obtain ⟨_, _, _, indexT, _, _, _, _⟩ := encrypt_rounds_effect t initT accessT outsideT n (by omega)
    have atLoop : prior.pc = CtrRoutine.encrypt.address base + 0x54#64 := by
      rw [cursorS, if_neg (by omega : n ≠ 10)]; exact pc
    obtain ⟨tail, output⟩ := encrypt_round_public_trace i next atLoop (accessS i) (accessT i) indexS indexT
      (replay_running_after frontS) (replay_running_after frontT) (frontS.keeps_code codeS) (frontT.keeps_code codeT)
    exact ⟨congrArg₂ List.append head tail, output⟩

end Crypto.AES128CTR.ARM64
