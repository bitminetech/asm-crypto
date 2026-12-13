import Proofs.Poly1305.X86AeadTraceParts
import Proofs.Poly1305.X86AeadCode
import Proofs.Poly1305.X86AeadCalls

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left write64_cells_outside write32_cells_outside read32_write32 read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (Event byteView byteView_write64 byteView_write32 byteView_read savedReg DataByte)
open Crypto.ChaCha20 (atByte readBytes)
open Crypto.ChaCha20.X86_64 (BlockAuthority BlockEntry BlockResult blockCounter
  blockLiteralRegion blockSize constantVector execute fromReg keyAddress counterAddress nonceAddress outputAddress readMem128_reference runBlock)

def keyLabel : AeadMode → CallLabel
  | .seal => .sealKey
  | .openPacket => .openKey

def keyArgsOffset : AeadMode → Nat
  | .seal => 0x40
  | .openPacket => 0x4f

private theorem key_caller (mode : AeadMode) : (keyLabel mode).caller = aeadRoutine mode := by
  cases mode <;> rfl

private theorem key_callee (mode : AeadMode) : (keyLabel mode).callee = .chaCha20 := by
  cases mode <;> rfl

theorem key_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (keyArgsOffset mode) aeadBlockArgs = true := by
  cases mode
  · exact fragments_checked.1
  · exact fragments_checked.2.1

def keyCounterWrite (frame : Word) : Crypto.ARM64.Imported.DataAccess := ⟨true, frame + 128#64, 4⟩

private theorem key_args_data (s : Cpu) (live : s.ms = none) :
    dataEvents aeadBlockArgs s = some [keyCounterWrite (s.regs.get .rsp)] := by
  simp only [aeadBlockArgs, dataEvents]
  rw [move_effect _ _ _ live]
  simp (config := {decide := true}) [keyCounterWrite, aeadSaveCounter, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, move, leaWord,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr, Ea.offset, BitVec.add_comm]

private theorem AeadInvocation.input_readonly {base mode} (call : AeadInvocation base mode)
    {r p} (member : r ∈ aeadInputs call.cpu call.text call.aad) (inRange : r.Contains p) :
    ¬ call.authority.writable p := by
  intro w
  rcases call.scopeRights.write p w with stack | out
  · exact call.stackInputs _ member _ ⟨stack, inRange⟩
  · exact call.outputInputs _ member _ ⟨out, inRange⟩

private theorem keep_readBytes {base mode} (call : AeadInvocation base mode) {out events}
    (replay : AeadReplay mode base call.authority call.cpu events out) {r}
    (member : r ∈ aeadInputs call.cpu call.text call.aad) :
    readBytes (byteView out.mem) r.base r.bytes = readBytes (byteView call.cpu.mem) r.base r.bytes := by
  apply Vector.ext
  intro i hi
  have readonly := call.input_readonly member (caller_region_contains_offset r (call.extent r member) i hi)
  have same := replay.keeps_unwritable _ readonly
  simp only [readBytes, Vector.getElem_ofFn, Crypto.X86_64.byteView_read, same]

theorem AeadReplay.keep_literal {base mode} (call : AeadInvocation base mode) {out events}
    (replay : AeadReplay mode base call.authority call.cpu events out) :
    out.readMem128 (aeadCipherLiteral base).base = constantVector := by
  rw [← call.constants, readMem128_reference, readMem128_reference]
  have read (i : Nat) (hi : i + 8 ≤ 16) :
      (byteView out.mem).read64 ((aeadCipherLiteral base).base + BitVec.ofNat 64 i) =
        (byteView call.cpu.mem).read64 ((aeadCipherLiteral base).base + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    have inside := caller_region_contains_offset (aeadCipherLiteral base) call.literalExtent (i + j.val)
      (by change i + j.val < 16; have := j.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    have same := replay.keeps_unwritable _ (call.literalReadonly _ inside)
    exact congrArg (fun b => some (none, b)) same
  have low := read 0 (by decide)
  change (byteView out.mem).read64 ((aeadCipherLiteral base).base + 0#64) = _ at low
  simp only [BitVec.add_zero] at low
  rw [low, read 8 (by decide)]

structure AeadBlockArgs {base mode} (call : AeadInvocation base mode) (s : Cpu) : Prop where
  pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode)
  live : s.ms = none
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  key : s.regs.get .rbx = (aeadKey call.cpu).base
  nonce : s.regs.get .rbp = (aeadNonce call.cpu).base

structure AeadBlockState {base mode} (call : AeadInvocation base mode) (out : Cpu) : Prop where
  pc : out.rip = resume base (keyLabel mode)
  stack : out.regs.get .rsp = aeadWorkspace call.cpu
  live : out.ms = none
  derived : readBytes (byteView out.mem) (aeadWorkspace call.cpu) 64 =
    Crypto.Reference.chacha20Block call.key 0 call.nonce

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem aead_derive_block {base mode} (call : AeadInvocation base mode) {s first}
    (prior : LinkedReplay (aeadRoutines mode) base call.authority call.cpu first s) (args : AeadBlockArgs call s) :
    ∃ out events, AeadReplay mode base call.authority call.cpu events out ∧ AeadBlockState call out ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ p, 268 ≤ (p - (aeadStack call.cpu).base).toNat → out.mem.read p = s.mem.read p) ∧
      ∃ argTrace block, events = first ++ argTrace ++ block ∧
        FragmentTrace aeadBlockArgs (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (keyArgsOffset mode)) [keyCounterWrite (aeadWorkspace call.cpu)] argTrace ∧
        BlockCallTrace base (keyLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base (aeadNonce call.cpu).base block := by
  let label := keyLabel mode
  let ready := execute aeadBlockArgs s
  let inside := enteredCall base label ready
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have caller : label.caller ∈ aeadRoutines mode := key_caller mode ▸ active
  have block : CallRoutine.chaCha20 ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := key_callee mode ▸ block
  obtain ⟨pc, memory, live, regs⟩ := aead_block_args_effect s args.live
  have accesses : dataEvents aeadBlockArgs s = some [keyCounterWrite (aeadWorkspace call.cpu)] := by
    rw [key_args_data s args.live, args.stack]
  have writeAllowed : DataGrants call.authority aeadBlockArgs s := by
    apply data_grants_of_events accesses
    intro a member p byte
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨i, hi, rfl⟩ := byte
    change i < 4 at hi
    change canonical (atByte (aeadWorkspace call.cpu + 128#64) i) = true ∧
      call.authority.writable (atByte (aeadWorkspace call.cpu + 128#64) i)
    have address : atByte (aeadWorkspace call.cpu + 128#64) i =
        (aeadStack call.cpu).base + BitVec.ofNat 64 (264 + i) := by
      rw [atByte, aead_workspace, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      change _ + (BitVec.ofNat 64 136 + BitVec.ofNat 64 (128 + i)) = _
      rw [← BitVec.ofNat_add, ← Nat.add_assoc]
    rw [address]
    exact call.stack_write (264 + i) (by omega)
  obtain ⟨start, run, argReplay⟩ := prior.fragment active (key_fragment mode) args.pc
    (call.code _ active) (call.codeGrants _ active) writeAllowed live
  have savedCounter : byteView ready.mem =
      (byteView s.mem).write32 (s.regs.get .rsp + 128#64) 0#32 := by
    rw [show ready.mem = _ from memory]
    exact byteView_write32 _ _ 0#32
  have codePC : ready.rip = callPC base label := by
    change ready.rip = _ at pc
    rw [pc, args.pc, BitVec.add_assoc]
    cases mode <;> rfl
  have sp : ready.regs.get .rsp = aeadWorkspace call.cpu := by
    change ready.regs = _ at regs
    rw [regs]
    simpa using args.stack
  have ahead : AeadReplay mode base call.authority call.cpu _ ready := .poly run
  have site := ahead.callReady call rfl label caller callee codePC live sp
  have key : keyAddress inside = (aeadKey call.cpu).base := by
    rw [keyAddress, enteredCall_reg _ _ _ _ (by decide), regs]
    simpa using args.key
  have nonce : nonceAddress inside = (aeadNonce call.cpu).base := by
    rw [nonceAddress, enteredCall_reg _ _ _ _ (by decide), regs]
    simpa using args.nonce
  have dst : outputAddress inside = aeadWorkspace call.cpu := by
    rw [outputAddress, enteredCall_reg _ _ _ _ (by decide), regs, Regs.get_set_same]
    exact args.stack
  have ctr : counterAddress inside = aeadWorkspace call.cpu + 128#64 := by
    rw [counterAddress, enteredCall_reg _ _ _ _ (by decide), regs,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsi), Regs.get_set_same, args.stack]
  have link : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
    change ((enteredCall base label ready).regs.get .rsp) = _
    rw [enteredCall, Regs.get_set_same, sp, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stackCtr : counterAddress inside = (aeadStack call.cpu).base + 264#64 := by
    rw [ctr, aead_workspace, BitVec.add_assoc]
    rfl
  have inMem : inside.mem = ready.mem.writeSize .q (inside.regs.get .rsp) (resume base label) := rfl
  have count : blockCounter inside = 0#32 := by
    unfold blockCounter
    rw [inMem, byteView_write64]
    have same (i : Nat) (hi : i < 4) :
        ((byteView ready.mem).write64 (inside.regs.get .rsp) (resume base label)).read8
            (counterAddress inside + BitVec.ofNat 64 i) =
        (byteView ready.mem).read8 (counterAddress inside + BitVec.ofNat 64 i) := by
      apply read8_of_cell
      apply write64_cells_outside
      rw [link, stackCtr, BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    simp only [Arm64.Memory.read32]
    rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]
    change (byteView ready.mem).read32 (counterAddress inside) = _
    rw [savedCounter, ctr, args.stack, read32_write32]
  have entryPC : inside.rip = routineAddress base .chaCha20 := key_callee mode ▸ rfl
  have image : Crypto.ChaCha20.X86_64.loaded (routineAddress base .chaCha20) inside := by
    have same : label.callee = .chaCha20 := key_callee mode
    simpa only [same] using site.target
  have keyMember : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have nonceMember : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  let code := call.codeGrants .chaCha20 block
  have sized : Crypto.Keccak256.byteLength (routineInstructions .chaCha20) = blockSize := by decide +kernel
  have allowed : BlockAuthority (routineAddress base .chaCha20) inside call.authority := by
    refine ⟨fun i hi => code.code i (sized ▸ hi), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [atByte, key]
      exact call.inputRead _ (by simp [aeadReads]) _
        (caller_region_contains_offset _ (call.extent _ keyMember) i hi)
    · intro i hi
      rw [atByte, stackCtr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (264 + i) (by omega)
    · intro i hi
      rw [atByte, nonce]
      exact call.inputRead _ (by simp [aeadReads]) _
        (caller_region_contains_offset _ (call.extent _ nonceMember) i hi)
    · intro i hi
      rw [atByte, dst, aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_write (136 + i) (by omega)
    · intro i hi
      exact call.literalRead _
        (caller_region_contains_offset (aeadCipherLiteral base) call.literalExtent i hi)
    · intro i hi
      rw [atByte, link, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_read (128 + i) (by omega)
  have entered : AeadReplay mode base call.authority call.cpu (first ++ start ++ callTrace label ready) inside :=
    ahead.append (.poly (site.start caller))
  have entry : BlockEntry inside := by
    refine ⟨by simp [inside, enteredCall, Cpu.stopped]; exact live, ?_, ?_, ?_, ?_⟩
    · rw [entryPC]
      exact entered.keep_literal call
    · rw [entryPC]
      exact (allowed.code 53 (by decide)).1
    · rw [enteredCall_return]
      exact site.canonicalResume
    · intro i hi
      rw [link, dst, aead_workspace, BitVec.add_assoc, bv_add_sub_add_left]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  obtain ⟨tail, execution, body, result, returned, stack, observe⟩ :=
    aead_block_call label ready site (key_callee mode) caller entry image allowed
  have resultLive : (runBlock inside).ms = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp result.live)
  have reference := result.reference
  have keyBytes := keep_readBytes call entered keyMember
  have nonceBytes := keep_readBytes call entered nonceMember
  change readBytes (byteView (enteredCall base label ready).mem) (aeadKey call.cpu).base 32 =
    readBytes (byteView call.cpu.mem) (aeadKey call.cpu).base 32 at keyBytes
  change readBytes (byteView (enteredCall base label ready).mem) (aeadNonce call.cpu).base 12 =
    readBytes (byteView call.cpu.mem) (aeadNonce call.cpu).base 12 at nonceBytes
  rw [dst, key, nonce, count, keyBytes, nonceBytes, call.keyEncoding, call.nonceEncoding] at reference
  have registers (i : Fin 6) : (runBlock inside).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have checked : ∀ j : Fin 6, savedReg j ≠ .rax ∧ savedReg j ≠ .rsp ∧
        GPR.rdi ≠ savedReg j ∧ GPR.rsi ≠ savedReg j ∧ GPR.rdx ≠ savedReg j ∧ GPR.rcx ≠ savedReg j := by
      decide +kernel
    obtain ⟨a, b, c, d, e, f⟩ := checked i
    rw [result.registers _ a b, enteredCall_reg _ _ _ _ b, regs,
      Regs.get_set_ne _ _ _ _ f, Regs.get_set_ne _ _ _ _ e, Regs.get_set_ne _ _ _ _ d,
      Regs.get_set_ne _ _ _ _ c]
  have frame (p : Word) (away : 268 ≤ (p - (aeadStack call.cpu).base).toNat) :
      (runBlock inside).mem.read p = s.mem.read p := by
    have width : 64 ≤ (p - outputAddress inside).toNat := by
      rw [dst, aead_workspace, copy_offset_distance _ _ 136 (by omega)]
      omega
    have cells := result.exterior p width
    change (byteView (runBlock inside).mem).cells p = (byteView inside.mem).cells p at cells
    have same : (byteView inside.mem).cells p = (byteView s.mem).cells p := by
      rw [inMem, byteView_write64, write64_cells_outside _ _ _ _ (by
          rw [link, copy_offset_distance _ _ 128 (by omega)]; omega), savedCounter]
      apply write32_cells_outside
      rw [args.stack, aead_workspace, BitVec.add_assoc]
      change 4 ≤ (p - ((aeadStack call.cpu).base + 264#64)).toNat
      rw [copy_offset_distance _ _ 264 (by omega)]
      omega
    rw [← byteView_read (runBlock inside).mem p, ← byteView_read s.mem p]
    exact read8_of_cell p (cells.trans same)
  have atStack : inside.regs.get .rsp = aeadWorkspace call.cpu - 8#64 := by
    rw [show inside = enteredCall base label ready from rfl, enteredCall, Regs.get_set_same, sp]
  have head : tail = callerObservation label (callPC base label) (aeadWorkspace call.cpu) ++ tail.tail := by
    rw (occs := .pos [1]) [observe]
    show callTrace label ready ++ tail.tail = _
    rw [callTrace, callerObservation, codePC, sp]
    rfl
  exact ⟨_, _, ahead.append execution, ⟨returned, stack.trans sp, resultLive, reference⟩, registers, frame,
    ⟨start, tail, rfl, FragmentTrace.of_replay argReplay args.pc live accesses,
      ⟨call.authority, inside, runBlock inside, body, head, entry, entryPC, atStack, key, ctr, nonce, dst⟩⟩⟩

end Crypto.Poly1305.X86_64
