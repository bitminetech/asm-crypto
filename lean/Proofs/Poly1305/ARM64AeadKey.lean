import Proofs.Poly1305.ARM64AeadEntry
import Proofs.Poly1305.ARM64MacInit

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (frameMem stack_mask)
open Crypto.ChaCha20 (readBytes wordAddress)
open Crypto.ChaCha20.ARM64 (BlockEntry frameBase key nonce counter counterPtr destination runBlock)
open EthLib.Cryptography.ChaCha20Poly1305 (poly1305Key)

def keyCall : AeadMode → CallId
  | .seal => .sealKey
  | .openPacket => .openKey

def initCall : AeadMode → CallId
  | .seal => .sealInit
  | .openPacket => .openInit

theorem key_call_offset (mode : AeadMode) :
    BitVec.ofNat 64 (keyCall mode).site.offset = aeadAcceptedOffset mode + 20#64 := by
  cases mode <;> decide +kernel

theorem key_routine (mode : AeadMode) :
    (keyCall mode).site.caller = aeadRoutine mode ∧ (keyCall mode).site.callee = .chaCha20 := by
  cases mode <;> exact ⟨rfl, rfl⟩

theorem init_routine (mode : AeadMode) :
    (initCall mode).site.caller = aeadRoutine mode ∧ (initCall mode).site.callee = .initialize := by
  cases mode <;> exact ⟨rfl, rfl⟩

theorem key_resume_then_init (base : Word) (mode : AeadMode) :
    (keyCall mode).resume base = (aeadRoutine mode).address base + BitVec.ofNat 64 ((keyCall mode).site.offset + 4) ∧
    (keyCall mode).resume base + 8#64 = (initCall mode).site.caller.address base + BitVec.ofNat 64 (initCall mode).site.offset := by
  cases mode
  · refine ⟨rfl, ?_⟩
    change LinkedRoutine.seal.address base + 104#64 + 8#64 = LinkedRoutine.seal.address base + 112#64
    rw [BitVec.add_assoc]
    rfl
  · refine ⟨rfl, ?_⟩
    change LinkedRoutine.openPacket.address base + 116#64 + 8#64 = LinkedRoutine.openPacket.address base + 124#64
    rw [BitVec.add_assoc]
    rfl

theorem key_args_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) (if mode = .seal then 80 else 92) aeadBlockArgs = true := by
  cases mode
  · exact aead_fragments_checked.1
  · exact aead_fragments_checked.2.1

theorem init_args_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) ((keyCall mode).site.offset + 4) aeadInitArgs = true := by
  cases mode
  · exact aead_fragments_checked.2.2.1
  · exact aead_fragments_checked.2.2.2.1

private theorem load_off_stack {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    (r : Region) (member : r ∈ aeadInputRegions call.cpu call.text call.aad) (i : Nat) (hi : i < r.bytes) :
    464 ≤ (r.base + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat :=
  caller_outside_delta _ call.stackExtent _ (fun hit => call.stackInputs r member _
    ⟨hit, caller_region_contains_offset _ (call.extent r member) i hi⟩)

theorem key_block_bytes (m : Arm64.Memory) (p : Word) (k : EthLib.Cryptography.ChaCha20Poly1305.Key)
    (n : EthLib.Cryptography.ChaCha20Poly1305.Nonce)
    (output : readBytes m p 64 = Crypto.Reference.chacha20Block k 0 n) :
    readBytes m p 32 = poly1305Key k n := by
  apply Vector.ext
  intro i inside
  have element := congrArg (fun v : Vector UInt8 64 => v[i]'(by omega)) output
  simpa only [poly1305Key, Vector.getElem_ofFn, readBytes] using element

private theorem block_setup_keeps (ops : List Arm64.Instr) (s : Arm64.State) (i : Fin 6)
    (which : ops = aeadBlockArgs ∨ ops = aeadInitArgs) :
    (runDecoded ops s).readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
  have check : ∀ j : Fin 6, (aeadBlockArgs ++ aeadInitArgs).all (fun ins =>
      (Crypto.Keccak256.ARM64.destinations ins).all fun r => decide (r ≠ .gpr (BitVec.ofNat 5 (19 + j.val)))) = true := by decide +kernel
  rcases which with rfl | rfl
  all_goals
    apply preserves_arguments
    · decide +kernel
    · intro op hit
      have present : op ∈ aeadBlockArgs ++ aeadInitArgs := by simp [hit]
      intro found
      have forbidden := List.all_eq_true.mp (List.all_eq_true.mp (check i) op present) _ found
      exact of_decide_eq_true forbidden rfl

def aeadStatePtr (s : Arm64.State) : Word := aeadWorkspace s + 64#64

def AeadSavedFrame (origin : Arm64.State) (m : Arm64.Memory) : Prop :=
  ∀ i < 96, let p := (aeadStack origin).base + BitVec.ofNat 64 (368 + i)
    m.cells p = (frameMem origin 96#64).cells p

theorem saved_dist (origin : Arm64.State) (i : Nat) (hi : i < 96) :
    (((aeadStack origin).base + BitVec.ofNat 64 (368 + i)) - (aeadStack origin).base).toNat = 368 + i := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

structure AeadKeyState (base : Word) (mode : AeadMode) (call : AeadInvocation base mode) (block : Arm64.Memory) (out : Arm64.State) : Prop where
  pc : out.pc = (initCall mode).resume base
  sp : out.sp = aeadWorkspace call.cpu
  live : out.status = .Running
  regs : ∀ i : Fin 5, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val))
  count : (out.readReg64 .x24).toNat = mode.ciphertextSize call.text.bytes
  key : readBytes block (aeadWorkspace call.cpu) 32 = poly1305Key call.key call.nonce
  state : out.mem = initStateMemory block (aeadStatePtr call.cpu) (readKeyWords block (aeadWorkspace call.cpu))
  frame : ∀ p, 464 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.cells p = call.cpu.mem.cells p
  saved : AeadSavedFrame call.cpu out.mem

structure AeadKeyTrace {base mode} (call : AeadInvocation base mode) (events : List InstructionObservation) : Prop where
  trace : ∃ called native init, let blockAddress := LinkedRoutine.chaCha20.address base
    events = stepEvents ((aeadRoutine mode).address base + aeadAcceptedOffset mode) (aeadWorkspace call.cpu)
      [[], [⟨true, aeadWorkspace call.cpu + 128#64, 4⟩], [], [], []] ++ native ++ stepEvents ((keyCall mode).resume base) (aeadWorkspace call.cpu) [[], []] ++ init ∧
    native = callEvent base (keyCall mode) (aeadWorkspace call.cpu) :: native.tail ∧
    Crypto.ChaCha20.ARM64.BlockEntry called ∧
    (Crypto.ChaCha20.ARM64.program blockAddress).CodeLoaded called.mem ∧
    called.pc = blockAddress ∧ called.sp = aeadWorkspace call.cpu ∧
    Crypto.ChaCha20.ARM64.key called = (aeadKey call.cpu).base ∧
    counterPtr called = aeadWorkspace call.cpu + 128#64 ∧
    Crypto.ChaCha20.ARM64.nonce called = (aeadNonce call.cpu).base ∧
    Crypto.ChaCha20.ARM64.destination called = aeadWorkspace call.cpu ∧
    called.readReg64 .lr = (keyCall mode).resume base ∧
    Crypto.ChaCha20.ARM64.Replay blockAddress called Crypto.ChaCha20.ARM64.blockPath native.tail (runBlock called) ∧
    HelperTrace base (initCall mode) ⟨aeadWorkspace call.cpu, aeadWorkspace call.cpu, aeadStatePtr call.cpu, 0, 0⟩ init

set_option maxRecDepth 8192 in
set_option maxHeartbeats 17000000 in
theorem aead_initialize_key {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    {s : Arm64.State} {first : List InstructionObservation} (prior : AeadReplay base call.cpu first s)
    (gate : GateState base mode call s) (accepts : gatesRead mode call.text.bytes.size call.capacity = none) :
    ∃ out events block, AeadReplay base call.cpu (first ++ events) out ∧ events.length ≤ 1082 ∧
      AeadKeyState base mode call block out ∧ AeadKeyTrace call events := by
  let prog := aeadRoutine mode
  let keyLabel := keyCall mode
  have pc : s.pc = prog.address base + BitVec.ofNat 64 (if mode = .seal then 80 else 92) := by
    have atCall := gate.pc
    rw [accepts] at atCall
    cases mode <;> exact atCall
  let ready := runDecoded aeadBlockArgs s
  have aligned : s.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [gate.sp, aeadWorkspace, stack_mask _ (aead_frame_aligned _ call.stackAlign 256 (by decide))]
    rfl
  have counterWrite : s.mem.canWrite (s.sp + 128#64) 4 = true := by
    rw [gate.sp, aead_workspace, BitVec.add_assoc]
    exact (prior.keeps_write _ _).trans (call.stack_canWrite 336 4 (by decide))
  obtain ⟨keyArg, counterArg, nonceArg, target, memory, stack, moved, live⟩ :=
    aead_block_args_effect s aligned counterWrite
  have begin : ready.pc = keyLabel.site.caller.address base + BitVec.ofNat 64 keyLabel.site.offset := by
    rw [moved, gate.pc, accepts, (key_routine mode).1, key_call_offset, BitVec.add_assoc]
    rfl
  let called := keyLabel.enter ready
  have sp : called.sp = aeadWorkspace call.cpu := (keyLabel.stack ready).trans (stack.trans gate.sp)
  have work := keyLabel.memory ready
  have keyPointer : key called = (aeadKey call.cpu).base :=
    (keyLabel.statePointer ready).trans (keyArg.trans (gate.args ⟨0, by decide⟩))
  have noncePointer : nonce called = (aeadNonce call.cpu).base :=
    (keyLabel.gpr ready 2#5 (by decide)).trans (nonceArg.trans (gate.args ⟨1, by decide⟩))
  have outputPointer : destination called = aeadWorkspace call.cpu :=
    (keyLabel.gpr ready 3#5 (by decide)).trans (target.trans gate.sp)
  have floor : frameBase called = (aeadStack call.cpu).base + 176#64 := by
    rw [frameBase, sp, aeadWorkspace, aeadStack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have counterPointer : counterPtr called = s.sp + 128#64 :=
    (keyLabel.secondArgument ready).trans counterArg
  have counterZero : counter called = 0#32 := by
    unfold counter
    rw [counterPointer, work, memory, read32_write32]
  have counterFrame : s.sp + 128#64 = (aeadStack call.cpu).base + 336#64 := by
    rw [gate.sp, aead_workspace, BitVec.add_assoc]
    rfl
  have noCounterWrite (p : Word) (outside : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
      (s.mem.write32 (s.sp + 128#64) 0#32).cells p = s.mem.cells p := by
    apply write32_cells_outside
    rw [counterFrame, copy_offset_distance _ _ 336 (by omega)]
    omega
  obtain ⟨setupEvents, setup, setupReplay⟩ := prior.fragment (r := prog) (key_args_checked mode) pc
    (call.code prog (by simp [prog, aeadRoutines])) (live.trans gate.live)
  have firstSite : CallReady base keyLabel ready := by
    refine ⟨begin, live.trans gate.live, ?_, ?_⟩
    · rw [(key_routine mode).1]
      exact setup.keeps_code _ (call.code prog (by simp [prog, aeadRoutines]))
    · rw [(key_routine mode).2]
      exact setup.keeps_code _ (call.code .chaCha20 (by simp [aeadRoutines]))
  have entry : BlockEntry called := by
    refine ⟨firstSite.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [sp, aeadWorkspace, stack_mask _ (aead_frame_aligned _ call.stackAlign 256 (by decide))]
      rfl
    · intro i hi
      rw [work, floor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact setup.keeps_read _ _ (call.stack_canRead _ _ (by omega))
    · intro i hi
      rw [work, floor, BitVec.add_assoc, ← BitVec.ofNat_add, setup.keeps_write]
      exact call.stack_canWrite _ _ (by omega)
    · intro i hi
      rw [work, wordAddress, keyPointer]
      exact setup.keeps_read _ _ (caller_region_read _ _ (call.extent (aeadKey call.cpu) (by simp [aeadInputRegions]))
        (call.inputRead (aeadKey call.cpu) (by simp [aeadReadRegions])) (4 * i) 4 (by change _ ≤ 32; omega))
    · rw [work, counterPointer, counterFrame]
      exact setup.keeps_read _ _ (call.stack_canRead 336 4 (by decide))
    · intro i hi
      rw [work, wordAddress, noncePointer]
      exact setup.keeps_read _ _ (caller_region_read _ _ (call.extent (aeadNonce call.cpu) (by simp [aeadInputRegions]))
        (call.inputRead (aeadNonce call.cpu) (by simp [aeadReadRegions])) (4 * i) 4 (by change _ ≤ 12; omega))
    · intro i hi
      rw [keyPointer, floor, copy_offset_distance _ _ 176 (by
        have := load_off_stack call (aeadKey call.cpu) (by simp [aeadInputRegions]) i hi
        omega)]
      have := load_off_stack call (aeadKey call.cpu) (by simp [aeadInputRegions]) i hi
      omega
    · intro i hi
      rw [counterPointer, counterFrame, floor, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [copy_offset_distance _ _ 176 (by
        rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 336 + i < 2 ^ 64)]
        omega)]
      rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 336 + i < 2 ^ 64)]
      omega
    · intro i hi
      rw [noncePointer, floor, copy_offset_distance _ _ 176 (by
        have := load_off_stack call (aeadNonce call.cpu) (by simp [aeadInputRegions]) i hi
        omega)]
      have := load_off_stack call (aeadNonce call.cpu) (by simp [aeadInputRegions]) i hi
      omega
    · intro i hi
      rw [work, wordAddress, outputPointer, aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add, setup.keeps_write]
      exact call.stack_canWrite _ _ (by omega)
  obtain ⟨blockEvents, block, blockReplay, facts, returned, blockSP, blockSeen⟩ := block_call keyLabel ready firstSite (key_routine mode).2 entry
  let expanded := runBlock called
  have keyReadBack : readBytes called.mem (key called) 32 = call.key := by
    rw [keyPointer, work, memory, ← call.keyEncoding]
    apply Vector.ext
    intro i hi
    have loc := caller_region_contains_offset _ (call.extent (aeadKey call.cpu) (by simp [aeadInputRegions])) i hi
    have kept := call.frame_preserves_inputs (aeadKey call.cpu) (by simp [aeadInputRegions]) _ loc
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8]
    rw [noCounterWrite _ ((by decide : 368 ≤ 464).trans (load_off_stack call _ (by simp [aeadInputRegions]) i hi)),
      gate.memory, kept]
  have nonceReadBack : readBytes called.mem (nonce called) 12 = call.nonce := by
    rw [noncePointer, work, memory, ← call.nonceEncoding]
    apply Vector.ext
    intro i hi
    have loc := caller_region_contains_offset _ (call.extent (aeadNonce call.cpu) (by simp [aeadInputRegions])) i hi
    have kept := call.frame_preserves_inputs (aeadNonce call.cpu) (by simp [aeadInputRegions]) _ loc
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8]
    rw [noCounterWrite _ ((by decide : 368 ≤ 464).trans (load_off_stack call _ (by simp [aeadInputRegions]) i hi)),
      gate.memory, kept]
  have result := facts.output
  rw [outputPointer, keyReadBack, nonceReadBack, counterZero] at result
  have otk := key_block_bytes expanded.mem (aeadWorkspace call.cpu) call.key call.nonce result
  have middle := setup.append block
  let beforeInit := runDecoded aeadInitArgs expanded
  let initLabel := initCall mode
  obtain ⟨stateArg, keyArg', expandMem, expandSP, next, running⟩ := aead_init_args_effect expanded
  have localStack : expanded.sp = aeadWorkspace call.cpu := blockSP.trans (stack.trans gate.sp)
  have atNext : beforeInit.pc = initLabel.site.caller.address base + BitVec.ofNat 64 initLabel.site.offset := by
    rw [next, returned]
    exact (key_resume_then_init base mode).2
  have ready' : expanded.pc = prog.address base + BitVec.ofNat 64 (keyLabel.site.offset + 4) :=
    returned.trans (key_resume_then_init base mode).1
  obtain ⟨initPrepEvents, prep, initPrepReplay⟩ := middle.fragment (r := prog) (init_args_checked mode) ready'
    (call.code prog (by simp [prog, aeadRoutines])) (running.trans facts.running)
  have initSite : CallReady base initLabel beforeInit := by
    refine ⟨atNext, running.trans facts.running, ?_, ?_⟩
    · rw [(init_routine mode).1]
      exact prep.keeps_code _ (call.code prog (by simp [prog, aeadRoutines]))
    · rw [(init_routine mode).2]
      exact prep.keeps_code _ (call.code .initialize (by simp [aeadRoutines]))
  have a : beforeInit.readReg64 .x1 = aeadStatePtr call.cpu := by rw [stateArg, localStack, aeadStatePtr]
  have b : beforeInit.readReg64 .x0 = aeadWorkspace call.cpu := keyArg'.trans localStack
  have initInput : InitMemory (initLabel.enter beforeInit) := by
    constructor
    · intro i hi
      rw [initLabel.memory, initLabel.statePointer, b, aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact prep.keeps_read _ _ (call.stack_canRead _ _ (by omega))
    · intro i hi
      rw [initLabel.memory, initLabel.secondArgument, a, aeadStatePtr, aead_workspace, prep.keeps_write,
        BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact call.stack_canWrite _ _ (by omega)
  obtain ⟨out, initEvents, executed, initCost, finalMemory, initBody⟩ :=
    init_call initLabel beforeInit initSite (init_routine mode).2 initInput
  let all := setupEvents ++ blockEvents ++ initPrepEvents ++ initEvents
  have traced : AeadReplay base call.cpu (first ++ all) out := by
    simpa only [all, List.append_assoc] using prep.append (AeadReplay.poly executed.replay)
  have blockKept (i : Fin 6) : expanded.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
    have preserved := congrFun facts.savedRegisters ⟨i.val + 1, by have := i.isLt; omega⟩
    have index : 18 + (i.val + 1) = 19 + i.val := by omega
    simp only [nonvolatile, Fin.val_mk, index] at preserved
    exact preserved.trans ((keyLabel.gpr ready _ (by
      intro eq
      have same := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : 19 + i.val < 2 ^ 5)] at same
      have := i.isLt
      omega)).trans (block_setup_keeps aeadBlockArgs s i (Or.inl rfl)))
  have kept (i : Fin 6) : out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
    have nn : BitVec.ofNat 5 (18 + (i.val + 1)) ≠ 30#5 := by
      intro same
      have value := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : 18 + (i.val + 1) < 2 ^ 5)] at value
      have := i.isLt
      omega
    have preserved := executed.keeps_gpr ⟨i.val + 1, by have := i.isLt; omega⟩ nn
    have index : 18 + (i.val + 1) = 19 + i.val := by omega
    simp only [Fin.val_mk, index] at preserved
    exact preserved.trans ((block_setup_keeps aeadInitArgs expanded i (Or.inr rfl)).trans (blockKept i))
  have actualMemory : out.mem = initStateMemory expanded.mem (aeadStatePtr call.cpu)
      (readKeyWords expanded.mem (aeadWorkspace call.cpu)) := by
    rw [finalMemory, a, b, expandMem]
  have restore (p : Word) (outside : 368 ≤ (p - (aeadStack call.cpu).base).toNat) :
      out.mem.cells p = (frameMem call.cpu 96#64).cells p := by
    have offset (n : Nat) (within : n ≤ 368) :
        (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 n)).toNat =
        (p - (aeadStack call.cpu).base).toNat - n := copy_offset_distance _ _ _ (within.trans outside)
    rw [actualMemory, initStateMemory_frame, facts.exterior, work, memory, noCounterWrite p outside, gate.memory]
    · rw [floor, offset 176 (by decide)]; omega
    · rw [outputPointer, aead_workspace, offset 208 (by decide)]; omega
    · rw [aeadStatePtr, aead_workspace, BitVec.add_assoc]
      change 64 ≤ (p - ((aeadStack call.cpu).base + 272#64)).toNat
      rw [offset 272 (by decide)]
      omega
  refine ⟨out, all, expanded.mem, traced, ?_, ⟨executed.returns, executed.sp.trans (expandSP.trans localStack),
    executed.replay.final_running, fun i => (kept ⟨i.val, by have := i.isLt; omega⟩).trans (gate.args i),
    (congrArg BitVec.toNat (kept ⟨5, by decide⟩)).trans (gate.count accepts),
    otk, actualMemory, ?_, ?_⟩, ?_⟩
  · have lenBlock : blockEvents.length = 1053 := by
      have n := blockReplay.event_count.trans Crypto.ChaCha20.ARM64.block_path_bound
      cases blockEvents <;> simp only [List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] at n ⊢ <;> omega
    dsimp only [all]
    rw [List.length_append, List.length_append, List.length_append, initCost,
      lenBlock, setupReplay.event_count, initPrepReplay.event_count]
    decide +kernel
  · intro p outside
    exact (restore p (by omega)).trans (aead_frame_untouched _ _ outside)
  · intro i hi
    apply restore
    rw [saved_dist _ _ hi]
    omega

  · have callSP : ready.sp = aeadWorkspace call.cpu := stack.trans gate.sp
    have calledPC : called.pc = LinkedRoutine.chaCha20.address base := by
      have fetched := keyLabel.fetched ready firstSite.pc firstSite.source firstSite.live
      exact fetched.2.1.trans (congrArg (fun r : LinkedRoutine => r.address base) (key_routine mode).2)
    have code : (Crypto.ChaCha20.ARM64.program (LinkedRoutine.chaCha20.address base)).CodeLoaded called.mem := by
      rw [work]
      change (LinkedRoutine.chaCha20.program base).CodeLoaded ready.mem
      simpa only [keyLabel, (key_routine mode).2] using firstSite.target
    have link : called.readReg64 .lr = (keyCall mode).resume base :=
      (keyLabel.fetched ready firstSite.pc firstSite.source firstSite.live).2.2.1
    have startPC : s.pc = (aeadRoutine mode).address base + aeadAcceptedOffset mode := by
      have h := gate.pc
      rwa [accepts] at h
    refine ⟨called, blockEvents, initEvents, ?_, ?_, entry, code, calledPC, sp, keyPointer, counterPointer.trans (congrArg (· + 128#64) gate.sp), noncePointer,
      outputPointer, link, blockReplay, initBody.init_trace initSite (init_routine mode).2 (expandSP.trans localStack) a b⟩
    · dsimp only [all]
      rw [setupReplay.decoded_events, initPrepReplay.decoded_events, block_arg_events s aligned counterWrite, init_arg_events, startPC,
        gate.sp, returned, localStack]
    · conv_lhs => rw [blockSeen, callSP]

end Crypto.Poly1305.ARM64
