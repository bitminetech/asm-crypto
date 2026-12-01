import Proofs.Poly1305.RISCV64AeadMac

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (copy_offset_distance)

def emitLabel : AeadMode → CallLabel
  | .seal => .sealEmit
  | .openPacket => .openEmit

def emitArgsOffset : AeadMode → Nat
  | .seal => 0x9e
  | .openPacket => 0x96

def aeadTagAddress (s : CPU) : Word := aeadWorkspace s + 144#64

theorem tag_address_offset (s : CPU) : aeadTagAddress s = (aeadStack s).base + 416#64 := by
  rw [aeadTagAddress, aead_workspace, BitVec.add_assoc]
  rfl

private theorem emit_caller (mode : AeadMode) : (emitLabel mode).caller = aeadRoutine mode := by cases mode <;> rfl
private theorem emit_callee (mode : AeadMode) : (emitLabel mode).callee = .emit := by cases mode <;> rfl

set_option maxRecDepth 8192 in
private theorem emit_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (emitArgsOffset mode) aeadEmitArgs = true := by
  cases mode <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem aead_emit_tag {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (block : Arm64.Memory) (ciphertext : ByteArray)
    (derived : readBytes block (aeadWorkspace call.cpu) 32 =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce)
    (pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode))
    (sp : s.reg 2#5 = aeadWorkspace call.cpu)
    (state : AeadPolyState s.mem (aeadStatePtr call.cpu) (readKeyWords block (aeadWorkspace call.cpu))
      (aeadAccumulator (initWord (readKeyWords block (aeadWorkspace call.cpu)) 3).toNat
        (initWord (readKeyWords block (aeadWorkspace call.cpu)) 4).toNat call.aad.bytes ciphertext)) :
    ∃ out args tail, AeadReplay mode base call.cpu (first ++ args ++ tail) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode)) s aeadEmitArgs args
        (execute aeadEmitArgs s) ∧
      ReturnedCall (aeadRoutines mode) base (emitLabel mode) (execute aeadEmitArgs s) out tail ∧
      Replay emitInstructions (routineAddress base .emit) (enteredCall base (emitLabel mode) (execute aeadEmitArgs s))
        emitProgram tail.tail out ∧
      out.reg 2#5 = aeadWorkspace call.cpu ∧
      readBytes out.mem (aeadTagAddress call.cpu) 16 =
        EthLib.Cryptography.ChaCha20Poly1305.poly1305 (EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce)
          (EthLib.Cryptography.ChaCha20Poly1305.macData call.aad.bytes ciphertext) ∧
      (∀ p, 16 ≤ (p - aeadTagAddress call.cpu).toNat → out.mem.cells p = s.mem.cells p) ∧
      (∀ r ∈ heldRegisters, out.reg r = s.reg r) ∧
      FragmentTrace aeadEmitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode)) [] args ∧
      LeafCallTrace emitProgram base (emitLabel mode) .emit
        [(2#5, aeadWorkspace call.cpu), (10#5, aeadStatePtr call.cpu), (11#5, aeadTagAddress call.cpu)] tail := by
  let ready := execute aeadEmitArgs s
  let label := emitLabel mode
  let inside := enteredCall base label ready
  have caller : label.caller ∈ aeadRoutines mode := by rw [show label.caller = _ from emit_caller mode]; simp [aeadRoutines]
  have active : CallRoutine.emit ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := emit_callee mode ▸ active
  have noData : DataGrants aeadEmitArgs s := by repeat' first | exact True.intro | exact rfl | constructor
  obtain ⟨args, staged, argRun⟩ := prior.fragment call (emit_fragment mode) pc noData
  obtain ⟨addr, mem, src, dst⟩ := emit_args_effect s
  change ready.pc = _ at addr
  change ready.mem = s.mem at mem
  change ready.reg 10#5 = _ at src
  change ready.reg 11#5 = _ at dst
  have atCall : ready.pc = callPC base label := by
    rw [addr, pc, BitVec.add_assoc]
    cases mode <;> rfl
  have readyStack : ready.reg 2#5 = aeadWorkspace call.cpu := (execute_keeps_register _ _ _ (by decide)).trans sp
  have site := staged.callReady call rfl label caller callee atCall
  have ensure := (staged.keeps_code (call.codeGrants _ active) (call.code _ active)).1
  have stateArg : ready.reg 10#5 = aeadStatePtr call.cpu := by rw [src, polyState, sp]; rfl
  have tagArg : ready.reg 11#5 = aeadTagAddress call.cpu := by rw [dst, tagDestination, sp]; rfl
  have inState : inside.reg 10#5 = aeadStatePtr call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans stateArg
  have inTag : inside.reg 11#5 = aeadTagAddress call.cpu := (enteredCall_reg _ _ _ _ (by decide)).trans tagArg
  have cells : inside.mem = ready.mem := rfl
  have rights : LeafGrants emitImage (routineAddress base .emit) inside := by
    refine ⟨ensure.align, ensure.executable, ?_, ?_, ?_, ?_⟩
    · change inside.mem.canRead (inside.reg 10#5) 64 = true
      rw [cells, inState, aead_state_address]
      exact (staged.memory_grants _ _).2 (call.stack_canRead 336 64 (by decide))
    · change (inside.reg 10#5).toNat % 8 = 0
      rw [inState, aeadStatePtr]
      exact aligned_add (aeadWorkspace call.cpu) 64#64 (aead_workspace_aligned call) (by decide)
    · change (inside.reg 11#5).toNat % 8 = 0
      rw [inTag, aeadTagAddress]
      exact aligned_add (aeadWorkspace call.cpu) 144#64 (aead_workspace_aligned call) (by decide)
    · change inside.mem.canWrite (inside.reg 11#5) 16 = true
      rw [cells, inTag, tag_address_offset, (staged.memory_grants _ _).1]
      exact call.stack_canWrite 416 16 (by decide)
  have reduced : stateAccumulator ready.mem (ready.reg 10#5) < 2 * modulus := by
    rw [mem, stateArg, state.value]
    exact state.bound.trans_le (by decide)
  obtain ⟨tail, ret, bytes, keep, body⟩ := emit_call label ready site (emit_callee mode) caller active rights reduced
  rw [stateArg, tagArg, mem, state.aead_tag_eq call.key call.nonce call.aad.bytes ciphertext derived] at bytes
  refine ⟨_, args, tail, staged.append (.poly ret.replay), argRun, ret, body, ret.stack.trans readyStack, bytes, ?_, ?_,
    FragmentTrace.of_replay argRun pc (by simp), ?_⟩
  · intro p far
    rw [keep p (by rwa [tagArg]), mem]
  · intro r member
    have checked : heldRegisters.all (fun r => r != 1#5 &&
        emitProgram.all (fun op => !(op.target == some r)) &&
        aeadEmitArgs.all (fun op => !(op.target == some r))) = true := by decide +kernel
    have fact := List.all_eq_true.mp checked _ member
    simp only [Bool.and_eq_true] at fact
    obtain ⟨⟨link, callee⟩, args⟩ := fact
    apply (body.keeps_register r ?_).trans ((enteredCall_reg _ _ _ _ (by simpa using link)).trans
      (execute_keeps_register _ _ _ args))
    intro op found
    simpa using (List.all_eq_true.mp callee _ found)
  · have head := ret.observation
    change tail = [.fetch ready.pc 4] :: tail.tail at head
    rw [atCall] at head
    have atBody : inside.pc = routineAddress base .emit := by simp only [inside, enteredCall, label, emit_callee]
    refine ⟨head, FragmentTrace.of_replay body atBody ?_⟩
    intro pair member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact enteredCall_link _ _ _
    · exact (enteredCall_reg _ _ _ 2#5 (by decide)).trans readyStack
    · exact inState
    · exact inTag

end Crypto.Poly1305.RISCV64
