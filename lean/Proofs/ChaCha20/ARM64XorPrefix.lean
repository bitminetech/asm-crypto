import Proofs.ChaCha20.ARM64XorWrapperTrace

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported Crypto.Baseline

open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem savedRegister
  writeWords writeWords_outside writeWords_canRead read64_eq_of_cells)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem xor_prefix_decoded : checkFragment (xorOffset + 28) xorPrefix = true := by decide +kernel

def xorCounterAddress (s : Arm64.State) : Address := s.readReg64 .x2
def xorCountAddress (s : Arm64.State) : Address := s.readReg64 .x4

/- The normalized pre-frame state is a reference intermediate. The linked replay
   starts at the public entry and executes the frame saves before these loads. -/
def xorBufferState (s : Arm64.State) : Arm64.State :=
  let count := s.mem.read64 (xorCountAddress s)
  (((s.writeReg32 .x2 (s.mem.read32 (xorCounterAddress s))).writeReg64 .x9 count).writeReg64
    .x4 (s.readReg64 .x5)).writeReg64 .x5 count |>.setPC (s.pc + 16#64)

private theorem first_load (s : Arm64.State)
    (read : s.mem.canRead (xorCounterAddress s) 4 = true) :
    execute (.ldr .W32 .W32 false .x2 (.Offset .x2 0#64)) s =
      (s.writeReg32 .x2 (s.mem.read32 (xorCounterAddress s))).advancePC := by
  change s.mem.canRead (s.readReg64 .x2) 4 = true at read
  simp [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x2,
    Arm64.State.readReg64, Arm64.State.writeReg32, xorCounterAddress] at read ⊢
  simp [read]

private theorem second_load (s : Arm64.State)
    (read : s.mem.canRead (xorCountAddress s) 8 = true) :
    execute (.ldr .W64 .W64 false .x9 (.Offset .x4 0#64)) s =
      (s.writeReg64 .x9 (s.mem.read64 (xorCountAddress s))).advancePC := by
  change s.mem.canRead (s.readReg64 .x4) 8 = true at read
  simp [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
    Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x4,
    Arm64.State.readReg64, xorCountAddress] at read ⊢
  simp [read]

private theorem move_reg (s : Arm64.State) (r d : Arm64.Reg) :
    execute (.logicalShift .W64 .ORR d .xzr r .LSL 0) s =
      (s.writeReg64 d (s.readReg64 r)).advancePC := by
  simp [execute, Arm64.execInstWithSvc, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem xor_prefix_effect (s : Arm64.State)
    (counter : s.mem.canRead (xorCounterAddress s) 4 = true)
    (count : s.mem.canRead (xorCountAddress s) 8 = true) :
    runDecoded xorPrefix s = xorBufferState s := by
  let firstState := (s.writeReg32 .x2 (s.mem.read32 (xorCounterAddress s))).advancePC
  have same : xorCountAddress firstState = xorCountAddress s := by
    simp (config := {decide := true}) [firstState, xorCountAddress, Arm64.Reg.x2, Arm64.Reg.x4,
      Arm64.State.readReg64, Arm64.State.writeReg32, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have nextRead : firstState.mem.canRead (xorCountAddress firstState) 8 = true := by rwa [same]
  change execute (.logicalShift .W64 .ORR .x5 .xzr .x9 .LSL 0)
    (execute (.logicalShift .W64 .ORR .x4 .xzr .x5 .LSL 0)
      (execute (.ldr .W64 .W64 false .x9 (.Offset .x4 0#64))
        (execute (.ldr .W32 .W32 false .x2 (.Offset .x2 0#64)) s))) = xorBufferState s
  rw [first_load _ counter]
  rw [second_load firstState nextRead, same, move_reg, move_reg]
  simp (config := {decide := true}) [firstState, xorBufferState, Arm64.Reg.x2, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x9, Arm64.State.readReg64, Arm64.State.writeReg32, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

def xorPrefixEvents (s : Arm64.State) : List InstructionObservation :=
  [⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, xorCounterAddress s, 4⟩]⟩,
   ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, [⟨false, xorCountAddress s, 8⟩]⟩,
   ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩,
   ⟨s.pc + 12#64, s.pc + 16#64, s.sp, s.sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem xor_prefix_replay {base : Address} (s : Arm64.State) (pc : s.pc = atByte base (xorOffset + 28))
    (running : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (counter : s.mem.canRead (xorCounterAddress s) 4 = true)
    (count : s.mem.canRead (xorCountAddress s) 8 = true) :
    Replay base s xorPrefix (xorPrefixEvents s) (xorBufferState s) := by
  have finish := xor_prefix_effect s counter count
  obtain ⟨events, replay, _⟩ := fragment_replay xor_prefix_decoded pc loaded (by rw [finish]; exact running)
  rw [finish] at replay
  cases replay with
  | step _ first tail =>
    cases tail with
    | step _ second tail =>
      cases tail with
      | step _ third tail =>
        cases tail with
        | step _ fourth closing =>
          have empty := List.eq_nil_of_length_eq_zero closing.event_count
          subst_vars
          let firstState := (s.writeReg32 .x2 (s.mem.read32 (xorCounterAddress s))).advancePC
          have same : xorCountAddress firstState = xorCountAddress s := by
            simp (config := {decide := true}) [firstState, xorCountAddress,
              Arm64.State.readReg64, Arm64.State.writeReg32, Arm64.State.writeReg64, Arm64.State.advancePC,
              Arm64.RegFile.read, Arm64.RegFile.write]
          have nextRead : firstState.mem.canRead (xorCountAddress firstState) 8 = true := by rwa [same]
          have h₁ := first_load s counter
          have h₂ := second_load firstState nextRead
          let c := Arm64.Instr.ldr .W32 .W32 false .x2 (.Offset .x2 0#64)
          let n := Arm64.Instr.ldr .W64 .W64 false .x9 (.Offset .x4 0#64)
          let x := Arm64.Instr.logicalShift .W64 .ORR .x4 .xzr .x5 .LSL 0
          let y := Arm64.Instr.logicalShift .W64 .ORR .x5 .xzr .x9 .LSL 0
          have shape : xorPrefixEvents s = [instructionObservation c s, instructionObservation n (execute c s),
              instructionObservation x (execute n (execute c s)),
              instructionObservation y (execute x (execute n (execute c s)))] := by
            have execution (i : Arm64.Instr) (s : Arm64.State) : Arm64.execInstWithSvc Arm64.noSyscalls i s = execute i s := rfl
            simp only [instructionObservation, execution, c, n, x, y]
            rw [h₁, h₂, move_reg, move_reg]
            simp (config := {decide := true}) [xorPrefixEvents, firstState, xorCounterAddress, xorCountAddress,
              dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.State.readReg64,
              Arm64.State.writeReg32, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
              Arm64.RegFile.write, BitVec.add_assoc]
          rw [shape]
          exact .step running first (.step (by rw [h₁]; exact running) second
            (.step (by rw [h₁, h₂]; exact running) third
              (.step (by rw [h₁, h₂, move_reg]; exact running) fourth closing)))

set_option maxHeartbeats 3500000 in
private theorem saved_buffers (s : Arm64.State) :
    xorCounterAddress (enteredState s 96#64) = xorCounterAddress s ∧
      xorCountAddress (enteredState s 96#64) = xorCountAddress s := by
  simp (config := {decide := true}) [xorCounterAddress, xorCountAddress, enteredState,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxHeartbeats 6000000 in
private theorem buffer_frame_commutes (s : Arm64.State)
    (counter : inputDisjoint s (xorCounterAddress s) 4)
    (count : inputDisjoint s (xorCountAddress s) 8) :
    xorBufferState (enteredState s 96#64) = enteredState (xorBufferState s) 96#64 := by
  have keep {p : Address} (off : 96 ≤ (p - wrapperFrame s).toNat) :
      (frameMem s 96#64).cells p = s.mem.cells p :=
    writeWords_outside _ _ _ 12 _ off
  have counterWord : (frameMem s 96#64).read32 (xorCounterAddress s) = s.mem.read32 (xorCounterAddress s) :=
    read32_of_cells _ (fun i => keep (counter i.val i.isLt))
  have countWord : (frameMem s 96#64).read64 (xorCountAddress s) = s.mem.read64 (xorCountAddress s) :=
    read64_eq_of_cells _ (fun i => keep (count i.val i.isLt))
  have saved : ∀ i, (xorBufferState s).readReg64 (savedRegister i) = s.readReg64 (savedRegister i) ∨ 12 ≤ i := by
    intro i
    by_cases hi : i < 12
    · left
      interval_cases i <;>
        simp (config := {decide := true}) [xorBufferState, Arm64.State.readReg64, Arm64.State.writeReg32,
          Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, savedRegister]
    · exact .inr (by omega)
  have words : frameMem (xorBufferState s) 96#64 = frameMem s 96#64 := by
    unfold frameMem
    have agree (n : Nat) (limit : n ≤ 12) :
        writeWords s.mem (s.sp - 96#64) (fun i => (xorBufferState s).readReg64 (savedRegister i)) n =
          writeWords s.mem (s.sp - 96#64) (fun i => s.readReg64 (savedRegister i)) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [writeWords, writeWords, ih (by omega), (saved n).resolve_right (by omega)]
    exact agree 12 (by decide)
  obtain ⟨ca, na⟩ := saved_buffers s
  let normalized := xorBufferState s
  change xorBufferState (enteredState s 96#64) = enteredState normalized 96#64
  unfold xorBufferState
  rw [ca, na]
  unfold enteredState
  rw [show frameMem normalized 96#64 = frameMem s 96#64 from words]
  simp (config := {decide := true}) [normalized, xorBufferState, Arm64.State.setMem, Arm64.State.setPC,
    Arm64.State.readReg64, Arm64.State.writeReg32, Arm64.State.writeReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, counterWord, countWord, BitVec.add_assoc,
    show (28#64 : Address) + 16#64 = 16#64 + 28#64 by decide]
  funext j
  by_cases equal : j = 29#5
  · subst j
    simp (config := {decide := true})
  · simp [equal]


theorem xor_start_pc {base : Address} {raw : Arm64.State} (pc : raw.pc = atByte base xorOffset) :
    (streamSetup (xorBufferState raw)).pc = atByte base (xorBodyOffset + 0x38) := by
  rw [(setup_values _).1]
  change raw.pc + 16#64 + 56#64 = _
  rw [pc]
  simp [atByte, xorBodyOffset, xorOffset, BitVec.add_assoc]

structure XorLinkedEntry (s : Arm64.State) : Prop where
  body : XorEntry (xorBufferState s)
  counterRead : s.mem.canRead (xorCounterAddress s) 4 = true
  countRead : s.mem.canRead (xorCountAddress s) 8 = true
  counterOutside : inputDisjoint s (xorCounterAddress s) 4
  countOutside : inputDisjoint s (xorCountAddress s) 8

theorem XorLinkedEntry.saved_reads {s : Arm64.State} (entry : XorLinkedEntry s) :
    let saved := enteredState s 96#64
    saved.mem.canRead (xorCounterAddress saved) 4 = true ∧
      saved.mem.canRead (xorCountAddress saved) 8 = true := by
  refine ⟨?_, ?_⟩
  · rw [(saved_buffers s).1]
    exact writeWords_canRead _ _ _ 12 _ _ entry.counterRead
  · rw [(saved_buffers s).2]
    exact writeWords_canRead _ _ _ 12 _ _ entry.countRead

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem xor_linked_setup_effect (s : Arm64.State) (entry : XorLinkedEntry s) :
    runDecoded xorLinkedSetup s = streamSetup (xorBufferState s) := by
  let savedState := enteredState s 96#64
  have enter := enter_code s 96#64 entry.body.aligned entry.body.frameAligned entry.body.savesWritable
  rw [xorLinkedSetup, run_append, run_append, enter]
  change runDecoded xorArgs (runDecoded xorPrefix savedState) = _
  rw [xor_prefix_effect savedState entry.saved_reads.1 entry.saved_reads.2,
    buffer_frame_commutes s entry.counterOutside entry.countOutside, xor_args_effect]
  rfl

theorem xor_linked_setup_replay {base : Address} (s : Arm64.State)
    (pc : s.pc = atByte base xorOffset)
    (code : (program base).CodeLoaded s.mem) (entry : XorLinkedEntry s) :
    ∃ events, Replay base s xorLinkedSetup events (streamSetup (xorBufferState s)) ∧
      (program base).CodeLoaded (streamSetup (xorBufferState s)).mem := by
  have setup := xor_linked_setup_effect s entry
  obtain ⟨events, replay, loaded⟩ := fragment_replay xor_fragments.1 pc code
    (by rw [setup]; exact entry.body.stream.block.live)
  rw [setup] at replay loaded
  exact ⟨events, replay, loaded⟩

def xorWholePath (s : Arm64.State) : List Arm64.Instr :=
  xorLinkedSetup ++ xorTailPath (xorBufferState s)

theorem xor_whole_allowed (s : Arm64.State) : (xorWholePath s).all localInstruction = true := by
  have first := permitted_list_is_local _ (fragment_permitted xor_fragments.1)
  simp [xorWholePath, first, xor_tail_allowed]

theorem xor_whole_bound (s : Arm64.State) :
    (xorWholePath s).length ≤ 28 + 1515 * ((remainingBytes (streamSetup (xorBufferState s)) + 63) / 64) := by
  have bound := xor_path_bound (xorBufferState s)
  simp only [xorWholePath, xorTailPath, xorPath, List.length_append] at bound ⊢
  change 18 + (_ + 9) ≤ _
  change 14 + _ + 9 ≤ _ at bound
  omega

theorem xor_whole_replay {base : Address} (s : Arm64.State)
    (pc : s.pc = atByte base xorOffset) (code : (program base).CodeLoaded s.mem)
    (entry : XorLinkedEntry s) :
    ∃ events, Replay base s (xorWholePath s) events (runXor (xorBufferState s)) := by
  obtain ⟨_, opening, loaded⟩ := xor_linked_setup_replay s pc code entry
  obtain ⟨_, body⟩ := xor_tail_replay _ entry.body (xor_start_pc pc) loaded
  exact ⟨_, opening.append body⟩

structure SameXorBuffers (a b : Arm64.State) : Prop where
  pc : a.pc = b.pc
  counter : xorCounterAddress a = xorCounterAddress b
  count : xorCountAddress a = xorCountAddress b
  stream : SameXorInputs (xorBufferState a) (xorBufferState b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7800000 in
private theorem xor_opening_public {base : Address} {s t : Arm64.State} {es et}
    (same : SameXorBuffers s t) (pc : s.pc = atByte base xorOffset)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (entryS : XorLinkedEntry s) (entryT : XorLinkedEntry t)
    (left : Replay base s xorLinkedSetup es (streamSetup (xorBufferState s)))
    (right : Replay base t xorLinkedSetup et (streamSetup (xorBufferState t))) : es = et := by
  have swap : xorLinkedSetup = Crypto.HMACSHA256.ARM64.saveCode 96#64 ++ (xorPrefix ++ xorArgs) := by rw [xorLinkedSetup, List.append_assoc]
  rw [swap] at left right
  obtain ⟨_, _, shapeS, saveS, restS⟩ := left.split (Crypto.HMACSHA256.ARM64.saveCode 96#64)
  obtain ⟨_, _, shapeT, saveT, restT⟩ := right.split (Crypto.HMACSHA256.ARM64.saveCode 96#64)
  have sameSP : s.sp = t.sp := same.stream.stack
  obtain ⟨saveObs, _, _⟩ := frame_observations saveS saveT (by decide +kernel) same.pc sameSP
  let savedS := enteredState s 96#64
  let savedT := enteredState t 96#64
  have saveEqS : runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) s = savedS :=
    enter_code s _ entryS.body.aligned entryS.body.frameAligned entryS.body.savesWritable
  have saveEqT : runDecoded (Crypto.HMACSHA256.ARM64.saveCode 96#64) t = savedT :=
    enter_code t _ entryT.body.aligned entryT.body.frameAligned entryT.body.savesWritable
  have savesAllowed : (Crypto.HMACSHA256.ARM64.saveCode 96#64).all permittedInstruction = true := by decide +kernel
  have loadedS := saveS.loaded_after savesAllowed codeS
  have loadedT := saveT.loaded_after savesAllowed codeT
  rw [saveEqS] at loadedS restS
  rw [saveEqT] at loadedT restT
  have rawS : savedS.pc = atByte base (xorOffset + 28) := by
    change s.pc + 28#64 = _
    rw [pc]
    exact atByte_add base xorOffset 28
  have rawT : savedT.pc = atByte base (xorOffset + 28) := by
    change t.pc + 28#64 = _
    rw [← same.pc, pc]
    exact atByte_add base xorOffset 28
  have prefixS := xor_prefix_replay savedS rawS restS.running loadedS entryS.saved_reads.1 entryS.saved_reads.2
  have prefixT := xor_prefix_replay savedT rawT restT.running loadedT entryT.saved_reads.1 entryT.saved_reads.2
  obtain ⟨_, _, tailS, readsS, argsS⟩ := restS.split xorPrefix
  obtain ⟨_, _, tailT, readsT, argsT⟩ := restT.split xorPrefix
  have effectS := xor_prefix_effect savedS entryS.saved_reads.1 entryS.saved_reads.2
  have effectT := xor_prefix_effect savedT entryT.saved_reads.1 entryT.saved_reads.2
  rw [effectS] at readsS argsS
  rw [effectT] at readsT argsT
  have savedSP : savedS.sp = savedT.sp := by
    change s.sp - 96#64 = t.sp - 96#64
    rw [sameSP]
  have counter : xorCounterAddress savedS = xorCounterAddress savedT :=
    (saved_buffers s).1.trans (same.counter.trans (saved_buffers t).1.symm)
  have count : xorCountAddress savedS = xorCountAddress savedT :=
    (saved_buffers s).2.trans (same.count.trans (saved_buffers t).2.symm)
  have readsObs : xorPrefixEvents savedS = xorPrefixEvents savedT := by
    simp only [xorPrefixEvents, rawS, rawT, savedSP, counter, count]
  obtain ⟨argsObs, _, _⟩ := frame_observations argsS argsT (by decide +kernel)
    (show savedS.pc + 16#64 = savedT.pc + 16#64 by rw [rawS, rawT]) savedSP
  rw [shapeS, shapeT, saveObs, tailS, tailT, readsS.same_events prefixS,
    readsT.same_events prefixT, readsObs, argsObs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem xor_whole_public_trace {base : Address} {s t : Arm64.State} {es et}
    (same : SameXorBuffers s t) (pc : s.pc = atByte base xorOffset)
    (codeS : (program base).CodeLoaded s.mem) (codeT : (program base).CodeLoaded t.mem)
    (entryS : XorLinkedEntry s) (entryT : XorLinkedEntry t)
    (left : Replay base s (xorWholePath s) es (runXor (xorBufferState s)))
    (right : Replay base t (xorWholePath t) et (runXor (xorBufferState t))) : es = et := by
  obtain ⟨_, _, eqS, frontS, remainS⟩ := left.split xorLinkedSetup
  obtain ⟨_, _, eqT, frontT, remainT⟩ := right.split xorLinkedSetup
  have loadedS := frontS.loaded_after (fragment_permitted xor_fragments.1) codeS
  have loadedT := frontT.loaded_after (fragment_permitted xor_fragments.1) codeT
  rw [xor_linked_setup_effect s entryS] at frontS remainS loadedS
  rw [xor_linked_setup_effect t entryT] at frontT remainT loadedT
  rw [eqS, eqT, xor_opening_public same pc codeS codeT entryS entryT frontS frontT,
    xor_tail_public_trace entryS.body entryT.body same.stream (xor_start_pc pc) loadedS loadedT remainS remainT]

end Crypto.ChaCha20.ARM64
