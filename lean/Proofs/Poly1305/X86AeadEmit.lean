import Proofs.Poly1305.X86AeadMac

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside address_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.X86_64 (Event byteView byteView_write64 savedReg)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute)

def emitLabel : AeadMode → CallLabel
  | .seal => .sealEmit
  | .openPacket => .openEmit

def emitArgsOffset : AeadMode → Nat
  | .seal => 0x114
  | .openPacket => 0x108

def aeadTagAddress (s : Cpu) : Word := aeadWorkspace s + 144#64

theorem tag_address_offset (s : Cpu) : aeadTagAddress s = (aeadStack s).base + 280#64 := by
  rw [aeadTagAddress, aead_workspace, BitVec.add_assoc]
  rfl

private theorem emit_caller (mode : AeadMode) : (emitLabel mode).caller = aeadRoutine mode := by cases mode <;> rfl
private theorem emit_callee (mode : AeadMode) : (emitLabel mode).callee = .emit := by cases mode <;> rfl

set_option maxRecDepth 8192 in
theorem emit_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (emitArgsOffset mode) aeadEmitArgs = true := by
  cases mode <;> decide +kernel

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 13000000 in
theorem aead_emit_tag {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) (block : Arm64.Memory) (ciphertext : ByteArray)
    (derived : readBytes block (aeadWorkspace call.cpu) 32 =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce)
    (pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode))
    (live : s.ms = none) (sp : s.regs.get .rsp = aeadWorkspace call.cpu)
    (state : AeadPolyState (byteView s.mem) (aeadStatePtr call.cpu) (readKeyWords block (aeadWorkspace call.cpu))
      (aeadAccumulator (initWord (readKeyWords block (aeadWorkspace call.cpu)) 3).toNat
        (initWord (readKeyWords block (aeadWorkspace call.cpu)) 4).toNat call.aad.bytes ciphertext)) :
    ∃ out args tail, AeadReplay mode base call.authority call.cpu (first ++ args ++ tail) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        call.authority s aeadEmitArgs args (execute aeadEmitArgs s) ∧
      ReturnedCall (aeadRoutines mode) base (emitLabel mode) call.authority (execute aeadEmitArgs s) out tail ∧
      Replay emitInstructions (routineAddress base .emit) call.authority
        (enteredCall base (emitLabel mode) (execute aeadEmitArgs s)) emitProgram tail.tail out ∧
      out.regs.get .rsp = aeadWorkspace call.cpu ∧
      readBytes (byteView out.mem) (aeadTagAddress call.cpu) 16 =
        EthLib.Cryptography.ChaCha20Poly1305.poly1305 (EthLib.Cryptography.ChaCha20Poly1305.poly1305Key call.key call.nonce)
          (EthLib.Cryptography.ChaCha20Poly1305.macData call.aad.bytes ciphertext) ∧
      (∀ p, 16 ≤ (p - aeadTagAddress call.cpu).toNat → 8 ≤ (p - ((aeadStack call.cpu).base + 128#64)).toNat →
        out.mem.read p = s.mem.read p) ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      FragmentTrace aeadEmitArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (emitArgsOffset mode)) [] args ∧
      LeafCallTrace emitImage base (emitLabel mode) .emit (aeadWorkspace call.cpu) (aeadStatePtr call.cpu)
        (aeadTagAddress call.cpu) tail := by
  let ready := execute aeadEmitArgs s
  let label := emitLabel mode
  let inside := enteredCall base label ready
  have caller : label.caller ∈ aeadRoutines mode := by rw [show label.caller = _ from emit_caller mode]; simp [aeadRoutines]
  have active : CallRoutine.emit ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := emit_callee mode ▸ active
  have noData : DataGrants call.authority aeadEmitArgs s := data_grants_of_events (emit_args_accesses s) (by simp)
  obtain ⟨addr, readyLive, mem, regs⟩ := emit_args_effect s live
  obtain ⟨args, staged, argRun⟩ := prior.fragment call (emit_fragment mode) pc noData readyLive
  change ready.rip = _ at addr
  change ready.mem = s.mem at mem
  change ready.regs = _ at regs
  have atCall : ready.rip = callPC base label := by
    rw [addr, pc, BitVec.add_assoc]
    cases mode <;> rfl
  have readyStack : ready.regs.get .rsp = aeadWorkspace call.cpu := by
    rw [regs]
    simpa [Regs.get_set_ne] using sp
  have site := staged.callReady call rfl label caller callee atCall readyLive readyStack
  have stateArg : ready.regs.get .rdi = aeadStatePtr call.cpu := by
    rw [regs]
    simp [Regs.get_set_ne, sp, aeadStatePtr]
  have tagArg : ready.regs.get .rsi = aeadTagAddress call.cpu := by
    rw [regs, Regs.get_set_same, sp]
    rfl
  have inState := (enteredCall_reg base label ready .rdi (by decide)).trans stateArg
  have inTag := (enteredCall_reg base label ready .rsi (by decide)).trans tagArg
  have link : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
    change (enteredCall base label ready).regs.get .rsp = _
    rw [enteredCall, Regs.get_set_same, readyStack, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have store : inside.mem = ready.mem.writeSize .q (inside.regs.get .rsp) (resume base label) := rfl
  have keepLink (p : Word) (outside : 8 ≤ (p - ((aeadStack call.cpu).base + 128#64)).toNat) :
      (byteView inside.mem).cells p = (byteView s.mem).cells p := by
    rw [store, link, mem, byteView_write64, write64_cells_outside]
    exact outside
  have placed := state.preserved (out := byteView inside.mem) (fun i hi => by
    apply keepLink
    rw [aead_state_address, sub_stack_offset _ 200 i 128 (by omega) (by decide)]
    omega)
  have rights : LeafGrants emitImage (routineAddress base .emit) call.authority inside := by
    refine ⟨(call.codeGrants _ active).code, ?_, ?_, ?_⟩
    · intro i hi
      change Readable call.authority (inside.regs.get .rdi + BitVec.ofNat 64 i)
      change i < 64 at hi
      rw [inState, aead_state_address, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (200 + i) (by omega)
    · intro i hi
      change Writable call.authority (inside.regs.get .rsi + BitVec.ofNat 64 i)
      change i < 16 at hi
      rw [inTag, tag_address_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (280 + i) (by omega)
    · intro i hi
      rw [linkPtr, link, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (128 + i) (by omega)
  have apart (j : Fin 8) : 16 ≤ ((enteredCall base label ready).regs.get .rsp + BitVec.ofNat 64 j.val -
      (enteredCall base label ready).regs.get .rsi).toNat := by
    rw [link, inTag, tag_address_offset, sub_stack_offset _ 128 j.val 280 (by have := j.isLt; omega) (by decide)]
    have := j.isLt
    omega
  have reduced : stateAccumulator (byteView inside.mem) (ready.regs.get .rdi) < 2 * modulus := by
    rw [stateArg, placed.value]
    exact placed.bound.trans_le (by decide)
  obtain ⟨tail, ret, bytes, keep, body⟩ := emit_call label ready site (emit_callee mode) caller active rights apart reduced
  rw [stateArg, tagArg, placed.aead_tag_eq call.key call.nonce call.aad.bytes ciphertext derived] at bytes
  refine ⟨_, args, tail, staged.append (.poly ret.replay), argRun, ret, body, ret.stack.trans readyStack, bytes, ?_, ?_,
    FragmentTrace.of_replay argRun pc readyLive (emit_args_accesses _), ?_⟩
  · intro p far away
    exact (keep p (by rwa [tagArg])).trans (read8_of_cell p (keepLink p away))
  · intro i
    have checked : ∀ j : Fin 6, GPR.rsi ≠ savedReg j ∧ GPR.rdi ≠ savedReg j := by decide +kernel
    rw [ret.saved i, regs, Regs.get_set_ne _ _ _ _ (checked i).1, Regs.get_set_ne _ _ _ _ (checked i).2]
  · have head : tail = callerObservation label (callPC base label) (aeadWorkspace call.cpu) ++ tail.tail := by
      rw (occs := .pos [1]) [ret.observation]
      rw [callTrace, callerObservation, atCall, readyStack]
      rfl
    have bodyPC : inside.rip = routineAddress base .emit := by
      change routineAddress base label.callee = _
      exact congrArg (routineAddress base) (emit_callee mode)
    have bodySP : linkPtr inside = aeadWorkspace call.cpu - 8#64 := by
      change (enteredCall base label ready).regs.get .rsp = _
      rw [enteredCall, Regs.get_set_same, readyStack]
    exact ⟨call.authority, inside, _, body, head, bodyPC, inState, inTag, bodySP⟩

end Crypto.Poly1305.X86_64
