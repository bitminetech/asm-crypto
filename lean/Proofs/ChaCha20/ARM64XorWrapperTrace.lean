import Proofs.ChaCha20.ARM64XorTrace

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

structure SameXorInputs (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  key : s.readReg64 .x0 = t.readReg64 .x0
  nonce : s.readReg64 .x1 = t.readReg64 .x1
  source : s.readReg64 .x3 = t.readReg64 .x3
  target : s.readReg64 .x4 = t.readReg64 .x4
  count : s.readReg64 .x5 = t.readReg64 .x5
  link : s.readReg64 .lr = t.readReg64 .lr

theorem setup_values (s : Arm64.State) :
    let out := streamSetup s
    out.pc = s.pc + 56#64 ∧ out.sp = s.sp - 160#64 ∧
    streamKey out = s.readReg64 .x0 ∧ streamNonce out = s.readReg64 .x1 ∧
    sourceBase out = s.readReg64 .x3 ∧ targetBase out = s.readReg64 .x4 ∧
    out.readReg64 .x24 = s.readReg64 .x5 := by
  simp (config := { decide := true }) [streamSetup, installXorArgs,
    Crypto.HMACSHA256.ARM64.enteredState, streamKey, streamNonce, sourceBase, targetBase,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24,
    Arm64.Reg.x29, Arm64.State.readReg32, Arm64.State.writeReg32, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]

theorem SameXorInputs.setup {s t : Arm64.State} (h : SameXorInputs s t) :
    SameStreamState (streamSetup s) (streamSetup t) := by
  obtain ⟨pc, sp, key, nonce, src, dst, count⟩ := setup_values s
  obtain ⟨pc', sp', key', nonce', src', dst', count'⟩ := setup_values t
  exact ⟨pc.trans ((congrArg (· + 56#64) h.pc).trans pc'.symm),
    sp.trans ((congrArg (· - 160#64) h.stack).trans sp'.symm),
    key.trans (h.key.trans key'.symm), nonce.trans (h.nonce.trans nonce'.symm),
    src.trans (h.source.trans src'.symm), dst.trans (h.target.trans dst'.symm),
    count.trans (h.count.trans count'.symm)⟩

private def frameObservation (i : Arm64.Instr) : Bool :=
  (ordinaryObservationForm i && sequentialInstruction i &&
    (accessRegisters i).all (fun r => decide (r = .sp))) ||
  (match i with
    | .stp .W64 .x29 .lr (.PreIndex .sp _) => true
    | .ldp .W64 false .x29 .lr (.PostIndex .sp _) => true
    | .addSubImm .W64 _ .sp .sp _ _ => true
    | _ => false)

set_option maxHeartbeats 3500000 in
private theorem pushed (s : Arm64.State) (n : Address)
    (live : (execute (.stp .W64 .x29 .lr (.PreIndex .sp n)) s).status = .Running) :
    (execute (.stp .W64 .x29 .lr (.PreIndex .sp n)) s).sp = s.sp + n := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] at live ⊢
  repeat' split at live
  all_goals try simp only [status_advance, status_set_mem, status_set_status, status_write_reg64, status_write_reg] at live
  all_goals first | contradiction | skip
  all_goals simp_all [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.writeReg]

set_option maxHeartbeats 3500000 in
private theorem popped (s : Arm64.State) (n : Address)
    (live : (execute (.ldp .W64 false .x29 .lr (.PostIndex .sp n)) s).status = .Running) :
    (execute (.ldp .W64 false .x29 .lr (.PostIndex .sp n)) s).sp = s.sp + n := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] at live ⊢
  repeat' split at live
  all_goals try simp only [status_advance, status_set_mem, status_set_status, status_write_reg64, status_write_reg] at live
  all_goals first | contradiction | skip
  all_goals simp_all [Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.writeReg]

private theorem stack_access_obs {i : Arm64.Instr} {s t : Arm64.State}
    (seq : sequentialInstruction i = true) (uses : (accessRegisters i).all (fun r => decide (r = .sp)) = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (sp' : (execute i s).sp = (execute i t).sp)
    (left : (execute i s).status = .Running) (right : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  have addr : RegistersAgree (accessRegisters i) s t := by
    intro r hr
    have same := List.all_eq_true.mp uses r hr
    rw [of_decide_eq_true same]
    exact sp
  simp only [instructionObservation, InstructionObservation.mk.injEq]
  exact ⟨pc, (sequential_pc i seq s left).trans
    ((congrArg (· + 4#64) pc).trans (sequential_pc i seq t right).symm),
    sp, sp', dataAccesses_eq_of_registers i s t addr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
private theorem frame_observations {base : Address} {s t u v : Arm64.State}
    {path : List Arm64.Instr} {a b : List InstructionObservation}
    (x : Replay base s path a u) (y : Replay base t path b v)
    (safe : path.all frameObservation = true) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    a = b ∧ u.pc = v.pc ∧ u.sp = v.sp := by
  induction x generalizing t v b with
  | nil => cases y; exact ⟨rfl, pc, sp⟩
  | @step s u i tail events _ _ next ih =>
    cases y with
    | step _ _ later =>
      have known := (Bool.and_eq_true_iff.mp safe).1
      have afterLeft := next.running
      have afterRight := later.running
      have same : instructionObservation i s = instructionObservation i t := by
        simp only [frameObservation, Bool.or_eq_true, Bool.and_eq_true] at known
        rcases known with ⟨⟨ordinary, seq⟩, uses⟩ | specific
        · have addr : RegistersAgree (accessRegisters i) s t := by
            intro r hr
            rw [of_decide_eq_true (List.all_eq_true.mp uses r hr)]
            exact sp
          have flow : ControlAgree i s t := by cases i <;> simp_all [sequentialInstruction, ControlAgree]
          exact ordinary_observation_eq i s t ordinary pc sp addr flow afterLeft afterRight
        · split at specific
          · apply stack_access_obs rfl rfl pc sp _ afterLeft afterRight
            rw [pushed _ _ afterLeft, pushed _ _ afterRight, sp]
          · apply stack_access_obs rfl rfl pc sp _ afterLeft afterRight
            rw [popped _ _ afterLeft, popped _ _ afterRight, sp]
          · exact sp_immediate_observation_eq _ _ _ s t pc sp
          · contradiction
      obtain ⟨trace, lastPC, lastSP⟩ := ih later (Bool.and_eq_true_iff.mp safe).2
        (congrArg InstructionObservation.nextPC same) (congrArg InstructionObservation.nextSP same)
      exact ⟨congrArg₂ List.cons same trace, lastPC, lastSP⟩

private def restores := xorExit.take 7
private def returns := Arm64.Instr.ret .lr

private theorem return_trace {base : Address} {s t a b : Arm64.State} {x y : List InstructionObservation}
    (left : Replay base s xorExit x a) (right : Replay base t xorExit y b)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (link : a.pc = b.pc) : x = y := by
  have shape : xorExit = restores ++ [returns] := by decide +kernel
  rw [shape] at left right
  obtain ⟨_, _, first, saves, closeA⟩ := left.split restores
  obtain ⟨_, _, second, loads, closeB⟩ := right.split restores
  obtain ⟨obs, finalPC, finalSP⟩ := frame_observations saves loads (by decide +kernel) pc sp
  rw [first, second, obs]
  cases closeA with
  | step _ _ tail =>
    cases closeB with
    | step _ _ finish =>
      cases tail
      cases finish
      have eq := control_observation_eq returns _ _ (by decide +kernel) finalPC finalSP link
      exact congrArg (fun e => _ ++ [e]) eq

attribute [local irreducible] runDecoded runChunks runXor

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7600000 in
theorem xor_public_trace {base : Address} {s t : Arm64.State}
    (a : XorEntry s) (b : XorEntry t) (input : SameXorInputs s t)
    (atEntry : s.pc = base + BitVec.ofNat 64 xorOffset)
    (imageA : (program base).CodeLoaded s.mem) (imageB : (program base).CodeLoaded t.mem)
    {obsA obsB : List InstructionObservation}
    (actualA : Replay base s (xorPath s) obsA (runXor s))
    (actualB : Replay base t (xorPath t) obsB (runXor t)) : obsA = obsB := by
  let u := streamSetup s
  let v := streamSetup t
  let n := (remainingBytes u + 63) / 64
  have setupA : runDecoded xorSetup s = u := xor_setup_effect s a.aligned a.frameAligned a.savesWritable
  have setupB : runDecoded xorSetup t = v := xor_setup_effect t b.aligned b.frameAligned b.savesWritable
  have shared : SameStreamState u v := input.setup
  have sameFuel : (remainingBytes v + 63) / 64 = n := by rw [← shared.length]
  have pathA : xorPath s = xorSetup ++ (chunksPath n u ++ xorExit) := by rw [xorPath, List.append_assoc]
  have pathB : xorPath t = xorSetup ++ (chunksPath n v ++ xorExit) := by
    change xorSetup ++ chunksPath ((remainingBytes v + 63) / 64) v ++ xorExit = _
    rw [List.append_assoc, sameFuel]
  rw [pathA] at actualA
  rw [pathB] at actualB
  obtain ⟨_, _, sa, topA, restA⟩ := actualA.split xorSetup
  obtain ⟨_, _, sb, topB, restB⟩ := actualB.split xorSetup
  obtain ⟨front, _, _⟩ := frame_observations topA topB (by decide +kernel) input.pc input.stack
  obtain ⟨_, _, ca, loopA, exitA⟩ := restA.split (chunksPath n u)
  obtain ⟨_, _, cb, loopB, exitB⟩ := restB.split (chunksPath n v)
  have codeA := topA.loaded_after (fragment_permitted xor_fragments.1) imageA
  have codeB := topB.loaded_after (fragment_permitted xor_fragments.1) imageB
  rw [setupA] at loopA exitA codeA
  rw [setupB] at loopB exitB codeB
  have bodyPC : u.pc = base + BitVec.ofNat 64 (xorOffset + 0x38) := by
    change (streamSetup s).pc = _
    rw [(setup_values s).1, atEntry]
    simp [xorOffset, BitVec.add_assoc]
  obtain ⟨_, one, two⟩ := chunks_public_replay n u v shared rfl a.stream b.stream bodyPC codeA codeB
  have splitRun {p q : Arm64.State} {code : List Arm64.Instr} {events : List InstructionObservation}
      (trace : Replay base p code events q) : runDecoded code p = q := by
    induction trace with
    | nil => simp only [runDecoded, List.foldl_nil]
    | step _ _ _ ih => simpa only [runDecoded, List.foldl_cons] using ih
  rw [splitRun one] at exitA
  rw [splitRun two] at exitB
  have resultA := stream_body n u rfl a.stream
  have resultB := stream_body n v sameFuel.symm b.stream
  have finish := return_trace exitA exitB
    (resultA.pc.trans ((congrArg (· + 116#64) shared.pc).trans resultB.pc.symm))
    (resultA.stack.trans (shared.stack.trans resultB.stack.symm))
    ((xor_serial s a).returns.trans (input.link.trans (xor_serial t b).returns.symm))
  rw [sa, sb, front, ca, cb, loopA.same_events one, loopB.same_events two, finish]

end Crypto.ChaCha20.ARM64
