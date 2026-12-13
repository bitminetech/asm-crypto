import Proofs.Poly1305.RISCV64AeadTraceParts
import Proofs.Poly1305.RISCV64AeadCode

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset caller_region_read
  caller_outside_delta bv_add_sub_add_left read32_write32 write32_cells_outside)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlot allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.RISCV64 (BlockEntry BlockGrants BlockResult blockSize blockInstructions runBlock
  reserveBlock initialReadsOutside frameBase stackWord counterReg)

def keyLabel : AeadMode → CallLabel
  | .seal => .sealKey
  | .openPacket => .openKey

def keyArgsOffset : AeadMode → Nat
  | .seal => 0x40
  | .openPacket => 0x4a

private theorem key_caller (mode : AeadMode) : (keyLabel mode).caller = aeadRoutine mode := by
  cases mode <;> rfl

private theorem key_callee (mode : AeadMode) : (keyLabel mode).callee = .chaCha20 := by
  cases mode <;> rfl

private theorem key_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (keyArgsOffset mode) aeadBlockArgs = true := by
  cases mode
  · exact fragments_checked.1
  · exact fragments_checked.2.1

private theorem key_args_data (s : CPU) :
    dataEvents aeadBlockArgs s = [.write (s.reg 2#5 + 128#64) .word] := by
  simp (config := {decide := true}) [aeadBlockArgs, dataEvents, moveReg, scalar, Op.step, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]

set_option maxRecDepth 8192 in
theorem block_prefix (s : CPU) (p : Word) (code : loaded (routineInstructions .chaCha20) p s) :
    Crypto.ChaCha20.RISCV64.loaded p s := by
  intro i hi
  have current := code i (by
    simp only [routineInstructions, byteLength, List.flatMap_append, List.length_append]
    change i < byteLength blockInstructions at hi
    change i < byteLength blockInstructions + _
    omega)
  simp only [routineInstructions, List.flatMap_append] at current
  change i < (blockInstructions.flatMap Array.toList).length at hi
  have full : i < ((blockInstructions.flatMap Array.toList) ++
      (Crypto.ChaCha20.RISCV64.xorInstructions.flatMap Array.toList)).length := by
    rw [List.length_append]
    omega
  let left := blockInstructions.flatMap Array.toList
  let right := Crypto.ChaCha20.RISCV64.xorInstructions.flatMap Array.toList
  rw [getElem!_pos (left ++ right) i full, List.getElem_append_left hi] at current
  change _ = left[i]!
  rw [getElem!_pos left i hi]
  exact current

theorem block_executable (s : CPU) (p : Word) (grants : CodeGrants (routineInstructions .chaCha20) p s) :
    s.mem.canExec p blockSize = true := by
  apply (allPerm_true_iff s.mem (·.x) p blockSize).mpr
  intro i hi
  have known : blockSize ≤ byteLength (routineInstructions .chaCha20) := by decide +kernel
  exact (allPerm_true_iff s.mem (·.x) p _).mp grants.executable i (by omega)

theorem AeadInvocation.input_off_stack {base mode} (call : AeadInvocation base mode) {r : Region}
    (member : r ∈ aeadInputs call.cpu call.text call.aad) (i : Nat) (hi : i < r.bytes) :
    544 ≤ (r.base + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat :=
  caller_outside_delta _ call.stackExtent _ (fun hit =>
    call.stackInputs r member _ ⟨hit, caller_region_contains_offset r (call.extent r member) i hi⟩)

private theorem input_under_frame {base mode} (call : AeadInvocation base mode) {r : Region}
    (member : r ∈ aeadInputs call.cpu call.text call.aad) :
    readBytes (writeWords call.cpu.mem (savedBase call.cpu) (fun i => call.cpu.reg (frameSlot i).register) 13)
      r.base r.bytes = readBytes call.cpu.mem r.base r.bytes := by
  apply Vector.ext
  intro i hi
  have off := call.input_off_stack member i hi
  have same := writeWords_outside call.cpu.mem (savedBase call.cpu)
    (fun j => call.cpu.reg (frameSlot j).register) 13 (r.base + BitVec.ofNat 64 i)
    (by
      rw [aead_saved, copy_offset_distance _ _ 432 (by omega)]
      change 104 ≤ _
      omega)
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]

structure AeadBlockState {base mode} (call : AeadInvocation base mode) (out : CPU) : Prop where
  pc : out.pc = resume base (keyLabel mode)
  arguments : GateArguments call out
  derived : readBytes out.mem (aeadWorkspace call.cpu) 64 =
    Crypto.Reference.chacha20Block call.key 0 call.nonce

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14500000 in
theorem aead_derive_block {base mode} (call : AeadInvocation base mode) {s first}
    (prior : LinkedReplay (aeadRoutines mode) base call.cpu first s)
    (arguments : GateArguments call s)
    (gatePC : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode))
    (initial : s.mem = writeWords call.cpu.mem (savedBase call.cpu) (fun i => call.cpu.reg (frameSlot i).register) 13) :
    ∃ out events, AeadReplay mode base call.cpu events out ∧ AeadBlockState call out ∧
      out.reg 22#5 = s.reg 22#5 ∧
      (∀ p, 404 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.cells p = s.mem.cells p) ∧
      ∃ args tail, events = first ++ args ++ tail ∧
        FragmentTrace aeadBlockArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode)) [(2#5, aeadWorkspace call.cpu)] args ∧
        BlockCallTrace base (keyLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base tail := by
  let label := keyLabel mode
  let ready := execute aeadBlockArgs s
  let inside := enteredCall base label ready
  let reserved := reserveBlock.step inside
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have caller : label.caller ∈ aeadRoutines mode := key_caller mode ▸ active
  have block : CallRoutine.chaCha20 ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := key_callee mode ▸ block
  obtain ⟨pc, memory, stack, key, count, nonce, destination⟩ := aead_block_args_effect s
  have ctrAddr : s.reg 2#5 + 128#64 = (aeadStack call.cpu).base + 400#64 := by
    rw [arguments.stack, aead_workspace, BitVec.add_assoc]
    rfl
  have accesses : dataEvents aeadBlockArgs s = [.write (aeadWorkspace call.cpu + 128#64) .word] := by
    rw [key_args_data, arguments.stack]
  have ctrAlign : (s.reg 2#5 + 128#64).toNat % 4 = 0 := by
    rw [arguments.stack]
    have h := aligned_add (aeadWorkspace call.cpu) 128#64 (by have h := aead_workspace_aligned call; omega) (by decide)
    omega
  have write : DataGrants aeadBlockArgs s := by
    apply data_grants_of_events
    intro a found
    rw [key_args_data] at found
    obtain rfl := List.mem_singleton.mp found
    change ((s.reg 2#5 + 128#64).toNat % 4 == 0 && s.mem.canWrite (s.reg 2#5 + 128#64) 4) = true
    have permitted := call.stack_canWrite 400 4 (by decide)
    have allowed : s.mem.canWrite (s.reg 2#5 + 128#64) 4 = true := by
      rw [prior.write_grant, ctrAddr]
      exact permitted
    simp only [ctrAlign, allowed, beq_self_eq_true, Bool.and_self]
  obtain ⟨middle, front, argReplay⟩ := prior.fragment active (key_fragment mode) gatePC
    (call.code _ active) (call.codeGrants _ active) write
  have atCall : ready.pc = callPC base label := by
    change ready.pc = _ at pc
    rw [pc, gatePC, BitVec.add_assoc]
    cases mode <;> rfl
  have head : AeadReplay mode base call.cpu (first ++ middle) ready := .poly front
  have site := head.callReady call rfl label caller callee atCall
  have keyArg : Crypto.ChaCha20.RISCV64.key inside = (aeadKey call.cpu).base :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (key.trans arguments.key)
  have nonceArg : Crypto.ChaCha20.RISCV64.nonce inside = (aeadNonce call.cpu).base :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (nonce.trans arguments.nonce)
  have dstArg : Crypto.ChaCha20.RISCV64.destination inside = aeadWorkspace call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (destination.trans arguments.stack)
  have ctrIn : inside.reg counterReg = s.reg 2#5 + 128#64 :=
    (enteredCall_reg _ _ _ _ (by decide)).trans count
  have counterArg : Crypto.ChaCha20.RISCV64.counter inside = 0#32 := by
    unfold Crypto.ChaCha20.RISCV64.counter
    rw [ctrIn, show inside.mem = ready.mem from rfl, memory, read32_write32]
  have workspace : inside.reg 2#5 = aeadWorkspace call.cpu :=
    (enteredCall_reg _ _ _ _ (by decide)).trans (stack.trans arguments.stack)
  have spill : frameBase inside = (aeadStack call.cpu).base + 176#64 := by
    rw [frameBase, workspace, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have memoryIn : inside.mem = ready.mem := rfl
  have reservedMem : reserved.mem = ready.mem := rfl
  have reservedSp : reserved.reg 2#5 = frameBase inside := by
    change ((inside.advance 2).put 2#5 (inside.reg 2#5 + -96#64)).reg 2#5 = _
    simp [Crypto.RISCV64.reg_put, frameBase, BitVec.sub_eq_add_neg]
  have reservedReg (r : Reg) (other : r ≠ 2#5) : reserved.reg r = inside.reg r := by
    apply Crypto.ChaCha20.RISCV64.Op.keeps_register
    exact fun h => other (Option.some.inj h).symm
  have keyMember : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have nonceMember : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have bound : (∀ i < 32, 544 ≤ ((aeadKey call.cpu).base + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat) ∧
      (∀ i < 12, 544 ≤ ((aeadNonce call.cpu).base + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat) :=
    ⟨call.input_off_stack keyMember, call.input_off_stack nonceMember⟩
  have outside (p : Word) (off : Nat) (hlen : off ≤ 544)
      (far : 544 ≤ (p - (aeadStack call.cpu).base).toNat) :
      544 - off ≤ (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 off)).toNat := by
    rw [copy_offset_distance _ _ off (by omega)]
    omega
  have entry : BlockEntry inside := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [enteredCall_link]
      exact site.resume_even
    · intro i hi
      change 64 ≤ (Crypto.ChaCha20.RISCV64.key inside + BitVec.ofNat 64 i - Crypto.ChaCha20.RISCV64.destination inside).toNat
      rw [keyArg, dstArg, aead_workspace]
      exact (by decide : 64 ≤ 544 - 272).trans (outside _ 272 (by decide) (bound.1 i hi))
    · intro i hi
      change 64 ≤ (Crypto.ChaCha20.RISCV64.nonce inside + BitVec.ofNat 64 i - Crypto.ChaCha20.RISCV64.destination inside).toNat
      rw [nonceArg, dstArg, aead_workspace]
      exact (by decide : 64 ≤ 544 - 272).trans (outside _ 272 (by decide) (bound.2 i hi))
    · intro i hi
      change 64 ≤ (inside.reg counterReg + BitVec.ofNat 64 i - Crypto.ChaCha20.RISCV64.destination inside).toNat
      rw [ctrIn, ctrAddr, dstArg, aead_workspace, BitVec.add_assoc, bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [keyArg, spill]
      exact (by decide : 96 ≤ 544 - 176).trans (outside _ 176 (by decide) (bound.1 i hi))
    · intro i hi
      rw [ctrIn, ctrAddr, spill, BitVec.add_assoc, bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    · intro i hi
      rw [nonceArg, spill]
      exact (by decide : 96 ≤ 544 - 176).trans (outside _ 176 (by decide) (bound.2 i hi))
    · intro i hi
      rw [spill, dstArg, aead_workspace, BitVec.add_assoc, bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  have image : Crypto.ChaCha20.RISCV64.loaded (routineAddress base .chaCha20) inside := by
    have same : label.callee = .chaCha20 := key_callee mode
    apply block_prefix
    simpa only [same] using site.calleeCode
  have actualCode := (front.keeps_code (call.codeGrants _ block) (call.code _ block)).1
  have readKey : call.cpu.mem.canRead (aeadKey call.cpu).base 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ (call.extent _ keyMember)
      (call.inputRead _ (by simp [aeadReads])) 0 32 (by change 0 + 32 ≤ 32; decide)
  have readNonce : call.cpu.mem.canRead (aeadNonce call.cpu).base 12 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ (call.extent _ nonceMember)
      (call.inputRead _ (by simp [aeadReads])) 0 12 (by change 0 + 12 ≤ 12; decide)
  have readPerm (p n) : reserved.mem.canRead p n = ready.mem.canRead p n := by
    rw [reservedMem]
  have writePerm (p n) : reserved.mem.canWrite p n = ready.mem.canWrite p n := by
    rw [reservedMem]
  have keyAt : Crypto.ChaCha20.RISCV64.key reserved = (aeadKey call.cpu).base :=
    (reservedReg 10#5 (by decide)).trans keyArg
  have nonceAt : Crypto.ChaCha20.RISCV64.nonce reserved = (aeadNonce call.cpu).base :=
    (reservedReg 12#5 (by decide)).trans nonceArg
  have outAt : Crypto.ChaCha20.RISCV64.destination reserved = aeadWorkspace call.cpu :=
    (reservedReg 13#5 (by decide)).trans dstArg
  have ctrAt : reserved.reg counterReg = s.reg 2#5 + 128#64 :=
    (reservedReg counterReg (by decide)).trans ctrIn
  have grants : BlockGrants (routineAddress base .chaCha20) reserved := by
    refine ⟨actualCode.align, ?_, keyAt.symm ▸ call.keyAlign, ctrAt.symm ▸ ctrAlign, nonceAt.symm ▸ call.nonceAlign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [reservedMem]
      exact block_executable _ _ actualCode
    · rw [outAt]
      have align := aead_workspace_aligned call
      omega
    · rw [reservedSp, frameBase, workspace, BitVec.sub_eq_add_neg]
      exact aligned_add (aeadWorkspace call.cpu) (-96#64) (aead_workspace_aligned call) (by decide)
    · rw [keyAt, readPerm]
      exact front.read_grant _ _ readKey
    · rw [ctrAt, ctrAddr, readPerm]
      exact front.read_grant _ _ (call.stack_canRead 400 4 (by decide))
    · rw [nonceAt, readPerm]
      exact front.read_grant _ _ readNonce
    · rw [outAt, aead_workspace, writePerm, front.write_grant]
      exact call.stack_canWrite 272 64 (by decide)
    · rw [reservedSp, spill, readPerm]
      exact front.read_grant _ _ (call.stack_canRead 176 96 (by decide))
    · rw [reservedSp, spill, writePerm, front.write_grant]
      exact call.stack_canWrite 176 96 (by decide)
  obtain ⟨tail, finish, body, result, returned, stackRestored, observation⟩ :=
    aead_block_call label ready site (key_callee mode) caller entry image grants
  have readKeySame := input_under_frame call keyMember
  have readNonceSame := input_under_frame call nonceMember
  have ref := result.output
  have insideRead (p : Word) (n : Nat)
      (apart : ∀ i < n, 544 ≤ (p + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat) :
      readBytes inside.mem p n = readBytes s.mem p n := by
    apply Vector.ext
    intro i hi
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, memoryIn, memory]
    have outsideCounter : 4 ≤ (p + BitVec.ofNat 64 i - (s.reg 2#5 + 128#64)).toNat := by
      rw [ctrAddr, copy_offset_distance _ _ 400 (by have := apart i hi; omega)]
      have := apart i hi
      omega
    rw [show ready.mem = _ from memory, write32_cells_outside _ _ _ _ outsideCounter]
  change readBytes (runBlock inside).mem (Crypto.ChaCha20.RISCV64.destination inside) 64 = _ at ref
  rw [dstArg] at ref
  have resultValue : readBytes (runBlock inside).mem (aeadWorkspace call.cpu) 64 =
        Crypto.Reference.chacha20Block call.key 0 call.nonce := by
    change _ = Crypto.Reference.chacha20Block
      (readBytes inside.mem (Crypto.ChaCha20.RISCV64.key inside) 32) (UInt32.ofBitVec (Crypto.ChaCha20.RISCV64.counter inside))
      (readBytes inside.mem (Crypto.ChaCha20.RISCV64.nonce inside) 12) at ref
    change readBytes _ (aeadKey call.cpu).base 32 = readBytes _ (aeadKey call.cpu).base 32 at readKeySame
    change readBytes _ (aeadNonce call.cpu).base 12 = readBytes _ (aeadNonce call.cpu).base 12 at readNonceSame
    rw [keyArg, nonceArg, counterArg, insideRead _ _ bound.1, insideRead _ _ bound.2, initial, readKeySame, readNonceSame, call.keyEncoding, call.nonceEncoding] at ref
    exact ref
  have safe (r : Reg) (index : Nat) (indexFits : index < 12) (slot : stackWord index = r)
      (before : ready.reg r = s.reg r) : (runBlock inside).reg r = s.reg r := by
    have exit := result.saved index indexFits
    rw [slot] at exit
    have unchanged : r ≠ 1#5 := by
      rw [← slot]
      have checked : ∀ j : Fin 12, stackWord j.val ≠ 1#5 := by decide +kernel
      exact checked ⟨index, indexFits⟩
    exact exit.trans ((enteredCall_reg _ _ _ _ unchanged).trans before)
  have preserved : GateArguments call (runBlock inside) := by
    refine ⟨stackRestored.trans (stack.trans arguments.stack), ?_, ?_, ?_, ?_, ?_⟩
    · exact (safe 9#5 1 (by decide) rfl (execute_keeps_register _ _ 9#5 (by decide))).trans arguments.key
    · exact (safe 18#5 2 (by decide) rfl (execute_keeps_register _ _ 18#5 (by decide))).trans arguments.nonce
    · exact (safe 19#5 3 (by decide) rfl (execute_keeps_register _ _ 19#5 (by decide))).trans arguments.text
    · exact (safe 20#5 4 (by decide) rfl (execute_keeps_register _ _ 20#5 (by decide))).trans arguments.aad
    · exact (safe 21#5 5 (by decide) rfl (execute_keeps_register _ _ 21#5 (by decide))).trans arguments.output
  have size : (runBlock inside).reg 22#5 = s.reg 22#5 := safe 22#5 6 (by decide) rfl
    (execute_keeps_register _ _ 22#5 (by decide))
  have frame (p : Word) (away : 404 ≤ (p - (aeadStack call.cpu).base).toNat) :
      (runBlock inside).mem.cells p = s.mem.cells p := by
    have exterior : 96 ≤ (p - frameBase inside).toNat := by
      rw [spill, copy_offset_distance _ _ 176 (by omega)]
      omega
    have destination : 64 ≤ (p - Crypto.ChaCha20.RISCV64.destination inside).toNat := by
      rw [dstArg, aead_workspace, copy_offset_distance _ _ 272 (by omega)]
      omega
    rw [result.exterior p exterior destination, memoryIn, memory]
    apply write32_cells_outside
    rw [ctrAddr, copy_offset_distance _ _ 400 (by omega)]
    omega
  exact ⟨runBlock inside, first ++ middle ++ tail, head.append finish, ⟨returned, preserved, resultValue⟩, size, frame,
    ⟨middle, tail, rfl, FragmentTrace.of_replay argReplay gatePC (by
      intro pair belongs
      obtain rfl := List.mem_singleton.mp belongs
      exact arguments.stack), ⟨inside, runBlock inside,
      body, observation, by simp only [inside, enteredCall, key_callee mode, label], enteredCall_link _ _ _,
      workspace, keyArg, ctrIn.trans (congrArg (· + 128#64) arguments.stack), nonceArg, dstArg⟩⟩⟩

end Crypto.Poly1305.RISCV64
