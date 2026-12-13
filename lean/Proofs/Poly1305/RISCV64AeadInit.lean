import Proofs.Poly1305.RISCV64AeadKey

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ChaCha20 (readBytes)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (copy_offset_distance)

def initLabel : AeadMode → CallLabel
  | .seal => .sealInit
  | .openPacket => .openInit

def initArgsOffset : AeadMode → Nat
  | .seal => 0x4c
  | .openPacket => 0x56

def aeadStatePtr (s : CPU) : Word := aeadWorkspace s + 64#64

theorem aead_state_address (s : CPU) : aeadStatePtr s = (aeadStack s).base + 336#64 := by
  rw [aeadStatePtr, aead_workspace, BitVec.add_assoc]
  rfl

private theorem init_caller (mode : AeadMode) : (initLabel mode).caller = aeadRoutine mode := by
  cases mode <;> rfl

private theorem init_callee (mode : AeadMode) : (initLabel mode).callee = .initialize := by
  cases mode <;> rfl

private theorem init_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (initArgsOffset mode) aeadInitArgs = true := by
  cases mode
  · exact fragments_checked.2.2.1
  · exact fragments_checked.2.2.2.1

private theorem init_args_no_data (s : CPU) : DataGrants aeadInitArgs s := by
  repeat' first | exact True.intro | exact rfl | constructor

theorem AeadReplay.fragment {base mode} (call : AeadInvocation base mode) {s events}
    (prior : AeadReplay mode base call.cpu events s)
    {off : Nat} {ops : List Op}
    (checked : checkFragment (routineInstructions (aeadRoutine mode)) off ops = true)
    (pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 off)
    (grants : DataGrants ops s) :
    ∃ observed, AeadReplay mode base call.cpu (events ++ observed) (execute ops s) ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        s ops observed (execute ops s) := by
  have hot : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  obtain ⟨permissions, code⟩ := prior.keeps_code (call.codeGrants _ hot) (call.code _ hot)
  obtain ⟨observed, tail⟩ := fragment_replay checked pc code permissions grants
  exact ⟨observed, prior.append (.poly (tail.linked hot)), tail⟩

theorem AeadReplay.memory_grants {base mode s t events} (run : AeadReplay mode base s events t)
    (p : Word) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n ∧ (s.mem.canRead p n = true → t.mem.canRead p n = true) := by
  induction run with
  | poly path => exact ⟨path.write_grant p n, path.read_grant p n⟩
  | block path platform =>
    clear platform
    induction path with
    | nil => exact ⟨rfl, id⟩
    | @step s t op tail events _ _ _ ih =>
      have head := Op.memory_grants (.core op) s p n
      exact ⟨ih.1.trans head.1, fun h => ih.2 (head.2 h)⟩
  | cipher path platform =>
    clear platform
    induction path with
    | nil => exact ⟨rfl, id⟩
    | @step s t op tail events _ _ _ ih =>
      have head := Op.memory_grants (.core op) s p n
      exact ⟨ih.1.trans head.1, fun h => ih.2 (head.2 h)⟩
  | append _ _ a b => exact ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩

structure AeadInitialized {base mode} (call : AeadInvocation base mode) (out : CPU) (before : Arm64.Memory) : Prop where
  pc : out.pc = resume base (initLabel mode)
  arguments : GateArguments call out
  state : out.mem = initStateMemory before (aeadStatePtr call.cpu) (readKeyWords before (aeadWorkspace call.cpu))
  derived : readBytes before (aeadWorkspace call.cpu) 64 = Crypto.Reference.chacha20Block call.key 0 call.nonce

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_initialize_poly1305 {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (block : AeadBlockState call s) :
    ∃ out events, AeadReplay mode base call.cpu events out ∧ AeadInitialized call out s.mem ∧ out.reg 22#5 = s.reg 22#5 ∧
      (∀ p, 400 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.cells p = s.mem.cells p) ∧
      ∃ args tail, events = first ++ args ++ tail ∧
        FragmentTrace aeadInitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (initArgsOffset mode)) [] args ∧
        LeafCallTrace initProgram base (initLabel mode) .initialize
          [(2#5, aeadWorkspace call.cpu), (11#5, aeadStatePtr call.cpu), (10#5, aeadWorkspace call.cpu)] tail := by
  let label := initLabel mode
  let ready := execute aeadInitArgs s
  let entered := enteredCall base label ready
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have caller : label.caller ∈ aeadRoutines mode := init_caller mode ▸ active
  have init : CallRoutine.initialize ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := init_callee mode ▸ init
  have startPC : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (initArgsOffset mode) := by
    rw [block.pc]
    cases mode <;> simp only [resume, callPC, keyLabel, encoding, CallLabel.caller, aeadRoutine, initArgsOffset,
      BitVec.add_assoc] <;> rfl
  obtain ⟨pc, memory, stack, target, source⟩ := aead_init_args_effect s
  obtain ⟨middle, before, argumentReplay⟩ := prior.fragment call (init_fragment mode) startPC (init_args_no_data s)
  have callPC' : ready.pc = callPC base label := by
    change ready.pc = _ at pc
    rw [pc, startPC, BitVec.add_assoc]
    cases mode <;> rfl
  have site := before.callReady call rfl label caller callee callPC'
  have image := (before.keeps_code (call.codeGrants _ init) (call.code _ init)).1
  have dst : statePtr entered = aeadStatePtr call.cpu := by
    change entered.reg 11#5 = _
    rw [enteredCall_reg _ _ _ _ (by decide), show ready.reg 11#5 = _ from target, block.arguments.stack]
    rfl
  have key : keyPtr entered = aeadWorkspace call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (source.trans block.arguments.stack)
  have inMem : entered.mem = ready.mem := rfl
  have grant : InitGrants (routineAddress base .initialize) entered := by
    refine ⟨image.align, ?_, ?_, Nat.mod_one _, ?_, ?_⟩
    · rw [inMem]
      exact image.executable
    · change entered.mem.canRead (keyPtr entered) 32 = true
      rw [inMem, key, aead_workspace]
      exact (before.memory_grants _ _).2 (call.stack_canRead 272 32 (by decide))
    · change (statePtr entered).toNat % 8 = 0
      rw [dst, aeadStatePtr]
      exact aligned_add (aeadWorkspace call.cpu) 64#64 (aead_workspace_aligned call) (by decide)
    · change entered.mem.canWrite (statePtr entered) 64 = true
      rw [inMem, dst, aead_state_address, (before.memory_grants _ _).1]
      exact call.stack_canWrite 336 64 (by decide)
  obtain ⟨tail, executed, leaf⟩ := init_call label ready site (init_callee mode) caller init grant
  have facts := (init_execution entered).2
  change (execute initProgram entered).mem =
    initStateMemory entered.mem (statePtr entered) (readKeyWords entered.mem (keyPtr entered)) at facts
  change ready.mem = s.mem at memory
  rw [dst, key, inMem, memory] at facts
  have holds (r : Reg) (_ : r ∈ argumentRegisters) : (execute initProgram entered).reg r = s.reg r := by
    have checks : ∀ j ∈ argumentRegisters,
        j ≠ 1#5 ∧ j ≠ 0#5 ∧ j ≠ 5#5 ∧ j ≠ 10#5 ∧ j ≠ 12#5 ∧ j ≠ 13#5 ∧ j ≠ 14#5 ∧ j ≠ 15#5 ∧ j ≠ 31#5 ∧
        aeadInitArgs.all (fun i => !(i.target == some j)) = true := by decide +kernel
    obtain ⟨link, zero, tmp, a0, a2, a3, a4, a5, last, stable⟩ := checks r ‹r ∈ argumentRegisters›
    exact (init_registers entered r zero tmp a0 a2 a3 a4 a5 last).trans
      ((enteredCall_reg _ _ _ _ link).trans (execute_keeps_register _ _ _ stable))
  have size : (execute initProgram entered).reg 22#5 = s.reg 22#5 :=
    (init_registers entered _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((enteredCall_reg _ _ _ _ (by decide)).trans (execute_keeps_register _ _ _ (by decide)))
  have frame (p : Word) (off : 400 ≤ (p - (aeadStack call.cpu).base).toNat) :
      (execute initProgram entered).mem.cells p = s.mem.cells p := by
    rw [facts, initStateMemory_frame]
    rw [aead_state_address, copy_offset_distance _ _ 336 (by omega)]
    omega
  refine ⟨_, _, before.append (.poly executed.replay),
    ⟨executed.returns, block.arguments.preserved holds, facts, block.derived⟩, size, frame,
    ⟨middle, tail, rfl, FragmentTrace.of_replay argumentReplay startPC (by simp), ?_⟩⟩
  have head := executed.observation
  change tail = [.fetch ready.pc 4] :: tail.tail at head
  rw [callPC'] at head
  have atLeaf : entered.pc = routineAddress base .initialize := by
    simp only [entered, enteredCall, init_callee mode, label]
  refine ⟨head, FragmentTrace.of_replay leaf atLeaf ?_⟩
  intro pair present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact enteredCall_link _ _ _
  · exact (enteredCall_reg _ _ _ 2#5 (by decide)).trans (stack.trans block.arguments.stack)
  · exact dst
  · exact key

end Crypto.Poly1305.RISCV64
