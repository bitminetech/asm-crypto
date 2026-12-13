import Proofs.Poly1305.RISCV64AeadAbsorb
import Proofs.Poly1305.RISCV64AeadInput
import Proofs.Poly1305.RISCV64AeadCipher

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.HMACSHA256 (copy_offset_distance)

inductive AbsorbPart where
  | associated
  | ciphertext
  | lengths

def absorbLabel (mode : AeadMode) (part : AbsorbPart) : CallLabel :=
  match mode, part with
  | .seal, .associated => .sealAad
  | .seal, .ciphertext => .sealData
  | .seal, .lengths => .sealLengths
  | .openPacket, .associated => .openAad
  | .openPacket, .ciphertext => .openData
  | .openPacket, .lengths => .openLengths

def absorbArgsOffset (mode : AeadMode) (part : AbsorbPart) : Nat :=
  match mode, part with
  | .seal, .associated => 0x6c
  | .seal, .ciphertext => 0x84
  | .seal, .lengths => 0x96
  | .openPacket, .associated => 0x64
  | .openPacket, .ciphertext => 0x7c
  | .openPacket, .lengths => 0x8e

def absorbArgs : AbsorbPart → List Op
  | .associated => aeadAadArgs
  | .ciphertext => aeadDataArgs
  | .lengths => aeadLengthsArgs

def absorbArgsBytes : AbsorbPart → Nat
  | .associated => 20
  | .ciphertext => 14
  | .lengths => 22

def aadAddress {base mode} (call : AeadInvocation base mode) : Word :=
  (aeadPayload (aeadAad call.cpu call.aad).base call.aad).base

def lengthsAddress (s : CPU) : Word := aeadWorkspace s + 128#64

private theorem absorb_caller (mode : AeadMode) (part : AbsorbPart) :
    (absorbLabel mode part).caller = aeadRoutine mode := by cases mode <;> cases part <;> rfl

private theorem absorb_callee (mode : AeadMode) (part : AbsorbPart) :
    (absorbLabel mode part).callee = .absorb := by cases mode <;> cases part <;> rfl

private theorem absorb_offset (mode : AeadMode) (part : AbsorbPart) :
    absorbArgsOffset mode part + absorbArgsBytes part = (encoding (absorbLabel mode part)).offset := by
  cases mode <;> cases part <;> decide

set_option maxRecDepth 8192 in
private theorem absorb_fragment (mode : AeadMode) (part : AbsorbPart) :
    checkFragment (routineInstructions (aeadRoutine mode)) (absorbArgsOffset mode part) (absorbArgs part) = true := by
  cases mode <;> cases part <;> decide +kernel

theorem aad_args_accesses (s : CPU) :
    dataEvents aeadAadArgs s = [.read (s.reg 20#5 + 8#64) .double, .read (s.reg 20#5 + 16#64) .double,
      .write (s.reg 2#5) .double, .write (s.reg 2#5 + 8#64) .double] := by
  simp (config := {decide := true}) [aeadAadArgs, aeadControlArgs, moveReg, dataEvents, scalar, loadImmediate, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step]

theorem lengths_args_accesses (s : CPU) :
    dataEvents aeadLengthsArgs s = [.read (s.reg 20#5 + 16#64) .double,
      .write (s.reg 2#5 + 128#64) .double, .write (s.reg 2#5 + 136#64) .double,
      .write (s.reg 2#5) .double, .write (s.reg 2#5 + 8#64) .double] := by
  simp (config := {decide := true}) [aeadLengthsArgs, aeadControlArgs, moveReg, dataEvents, scalar, loadImmediate, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step]

theorem AeadReplay.aad_header_read {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (header : s.reg 20#5 = (aeadAad call.cpu call.aad).base)
    (off : Nat) (fit : off + 8 ≤ 24) (modulus : (BitVec.ofNat 64 off).toNat % 8 = 0) :
    (Access.read (s.reg 20#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  rw [header]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨aligned_add _ _ call.aadAlign modulus, (prior.memory_grants _ _).2 ?_⟩
  exact call.header_read _ (by simp [aeadReads, aeadAad]) call.aad_header off fit

theorem data_args_accesses (s : CPU) :
    dataEvents aeadDataArgs s = [.write (s.reg 2#5) .double, .write (s.reg 2#5 + 8#64) .double] := by
  simp (config := {decide := true}) [aeadDataArgs, aeadControlArgs, dataEvents, scalar, moveReg,
    loadImmediate, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step]

theorem aead_stack_double_write {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (stack : s.reg 2#5 = aeadWorkspace call.cpu)
    (i : Nat) (fit : 272 + i + 8 ≤ 544) (aligned : (BitVec.ofNat 64 i).toNat % 8 = 0) :
    (Access.write (s.reg 2#5 + BitVec.ofNat 64 i) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  rw [stack]
  refine ⟨aligned_add _ _ (aead_workspace_aligned call) aligned, ?_⟩
  rw [aead_workspace, BitVec.add_assoc, ← BitVec.ofNat_add, (prior.memory_grants _ _).1]
  exact call.stack_canWrite (272 + i) 8 fit

theorem aead_aad_args_grants {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (header : s.reg 20#5 = (aeadAad call.cpu call.aad).base)
    (stack : s.reg 2#5 = aeadWorkspace call.cpu) : DataGrants aeadAadArgs s := by
  apply data_grants_of_events
  rw [aad_args_accesses]
  intro a present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact prior.aad_header_read call header 8 (by decide) (by decide)
  · exact prior.aad_header_read call header 16 (by decide) (by decide)
  · simpa using aead_stack_double_write call prior stack 0 (by decide) (by decide)
  · exact aead_stack_double_write call prior stack 8 (by decide) (by decide)

theorem aead_lengths_args_grants {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (header : s.reg 20#5 = (aeadAad call.cpu call.aad).base) (stack : s.reg 2#5 = aeadWorkspace call.cpu) :
    DataGrants aeadLengthsArgs s := by
  apply data_grants_of_events
  rw [lengths_args_accesses]
  intro a present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact prior.aad_header_read call header 16 (by decide) (by decide)
  · exact aead_stack_double_write call prior stack 128 (by decide) (by decide)
  · exact aead_stack_double_write call prior stack 136 (by decide) (by decide)
  · simpa using aead_stack_double_write call prior stack 0 (by decide) (by decide)
  · exact aead_stack_double_write call prior stack 8 (by decide) (by decide)

structure AbsorbSetup {base mode} (call : AeadInvocation base mode) (part : AbsorbPart) (s : CPU) : Prop where
  pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (absorbArgsOffset mode part)
  stack : s.reg 2#5 = aeadWorkspace call.cpu

structure PreparedAbsorb {base mode} (call : AeadInvocation base mode) (part : AbsorbPart) (s : CPU)
    (source : Word) (n : Nat) : Prop where
  grants : DataGrants (absorbArgs part) s
  pc : (execute (absorbArgs part) s).pc = s.pc + BitVec.ofNat 64 (absorbArgsBytes part)
  ptr : (execute (absorbArgs part) s).reg 10#5 = aeadStatePtr call.cpu
  bytes : (execute (absorbArgs part) s).reg 11#5 = source
  control : (execute (absorbArgs part) s).reg 12#5 = aeadWorkspace call.cpu
  count : blocksInputCount (execute (absorbArgs part) s) = n
  pad : blocksPadWord (execute (absorbArgs part) s) = 1#64

def heldRegisters : List Reg := [2#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5]

private theorem absorb_keeps (part : AbsorbPart) (s : CPU) (r : Reg) (held : r ∈ heldRegisters) :
    (execute (absorbArgs part) s).reg r = s.reg r := by
  have all (part : AbsorbPart) :
      heldRegisters.all (fun r => (absorbArgs part).all (fun op => !(op.target == some r))) = true := by
    cases part <;> decide +kernel
  exact execute_keeps_register _ _ _ (List.all_eq_true.mp (all part) _ held)

theorem prepare_associated {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (setup : AbsorbSetup call .associated s) (aad : s.reg 20#5 = (aeadAad call.cpu call.aad).base) :
    PreparedAbsorb call .associated s (aadAddress call) call.aad.bytes.size ∧
      (execute aeadAadArgs s).mem = aeadControlMemory s.mem (aeadWorkspace call.cpu) (aadCount s) := by
  obtain ⟨pc, memory, ptr, src, ctrl⟩ := aad_args_effect s
  obtain ⟨src', count'⟩ := prior.aad_source call aad
  refine ⟨⟨aead_aad_args_grants call prior aad setup.stack, pc, ?_, src.trans src', ctrl.trans setup.stack, ?_, ?_⟩,
    by rw [memory, setup.stack]⟩
  · change (execute aeadAadArgs s).reg 10#5 = _
    rw [ptr, polyState, setup.stack]
    rfl
  · change blocksInputCount (execute aeadAadArgs s) = _
    rw [blocksInputCount, blocksCountWord, ctrl, memory, aead_control_memory_count, count',
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.aad_count_fits]
  · change blocksPadWord (execute aeadAadArgs s) = _
    rw [blocksPadWord, ctrl, memory, aead_control_memory_pad]

theorem prepare_ciphertext {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (setup : AbsorbSetup call .ciphertext s)
    (addr : s.reg 23#5 = ciphertextAddress call) (size : (s.reg 22#5).toNat = cipherCount call) :
    PreparedAbsorb call .ciphertext s (ciphertextAddress call) (cipherCount call) ∧
      (execute aeadDataArgs s).mem = aeadControlMemory s.mem (aeadWorkspace call.cpu) (s.reg 22#5) := by
  obtain ⟨pc, memory, ptr, src, ctrl⟩ := data_args_effect s
  have data : DataGrants aeadDataArgs s := by
    apply data_grants_of_events
    rw [data_args_accesses]
    intro a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · simpa using aead_stack_double_write call prior setup.stack 0 (by decide) (by decide)
    · exact aead_stack_double_write call prior setup.stack 8 (by decide) (by decide)
  refine ⟨⟨data, pc, ?_, src.trans addr, ctrl.trans setup.stack, ?_, ?_⟩, by rw [memory, setup.stack]⟩
  · change (execute aeadDataArgs s).reg 10#5 = _
    rw [ptr, polyState, setup.stack]
    rfl
  · change blocksInputCount (execute aeadDataArgs s) = _
    rw [blocksInputCount, blocksCountWord, ctrl, memory, aead_control_memory_count, size]
  · change blocksPadWord (execute aeadDataArgs s) = _
    rw [blocksPadWord, ctrl, memory, aead_control_memory_pad]

theorem prepare_lengths {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (setup : AbsorbSetup call .lengths s) (aad : s.reg 20#5 = (aeadAad call.cpu call.aad).base) :
    PreparedAbsorb call .lengths s (lengthsAddress call.cpu) 16 ∧
      (execute aeadLengthsArgs s).mem = aeadControlMemory
        ((s.mem.write64 (lengthsAddress call.cpu) (aadCount s)).write64 (lengthsAddress call.cpu + 8#64) (s.reg 22#5))
        (aeadWorkspace call.cpu) 16#64 := by
  obtain ⟨pc, memory, ptr, src, ctrl⟩ := lengths_args_effect s
  refine ⟨⟨aead_lengths_args_grants call prior aad setup.stack, pc, ?_, ?_, ctrl.trans setup.stack, ?_, ?_⟩, ?_⟩
  · change (execute aeadLengthsArgs s).reg 10#5 = _
    rw [ptr, polyState, setup.stack]
    rfl
  · change (execute aeadLengthsArgs s).reg 11#5 = _
    rw [src, lengthSource, setup.stack]
    rfl
  · change blocksInputCount (execute aeadLengthsArgs s) = _
    rw [blocksInputCount, blocksCountWord, ctrl, memory, aead_control_memory_count]
    rfl
  · change blocksPadWord (execute aeadLengthsArgs s) = _
    rw [blocksPadWord, ctrl, memory, aead_control_memory_pad]
  · rw [memory, lengthSource, setup.stack]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem absorb_prepared {base mode} (call : AeadInvocation base mode) {s first} (part : AbsorbPart)
    (prior : AeadReplay mode base call.cpu first s) (setup : AbsorbSetup call part s)
    {source n key acc} (args : PreparedAbsorb call part s source n)
    (state : AeadPolyState (execute (absorbArgs part) s).mem (aeadStatePtr call.cpu) key acc)
    (aligned : source.toNat % 8 = 0)
    (read : ∀ i w, i + w ≤ n → call.cpu.mem.canRead (source + BitVec.ofNat 64 i) w = true)
    (away : ∀ i < n, 24 ≤ (source + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat) :
    ∃ out pre body, AeadReplay mode base call.cpu (first ++ pre ++ body) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        s (absorbArgs part) pre (execute (absorbArgs part) s) ∧
      ReturnedCall (aeadRoutines mode) base (absorbLabel mode part) (execute (absorbArgs part) s) out body ∧
      BlocksReplay (routineAddress base .absorb)
        (enteredCall base (absorbLabel mode part) (execute (absorbArgs part) s))
        (blocksPath (blocksInputCount (enteredCall base (absorbLabel mode part) (execute (absorbArgs part) s)))) body.tail out ∧
      AeadPolyState out.mem (aeadStatePtr call.cpu) key
        (nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat acc
          (messageChunks (messageAt (execute (absorbArgs part) s).mem source n)) true) ∧
      (∀ r ∈ heldRegisters, out.reg r = s.reg r) ∧
      (∀ p, 24 ≤ (p - aeadAbsorbFloor call.cpu).toNat → 24 ≤ (p - aeadStatePtr call.cpu).toNat →
        out.mem.cells p = (execute (absorbArgs part) s).mem.cells p) ∧
      AbsorbCallTrace base (absorbLabel mode part) (aeadWorkspace call.cpu) (aeadStatePtr call.cpu) source n body := by
  let label := absorbLabel mode part
  have member : (absorbLabel mode part).caller ∈ aeadRoutines mode := by
    rw [absorb_caller]
    simp [aeadRoutines]
  obtain ⟨pre, ran, argumentReplay⟩ := prior.fragment call (absorb_fragment mode part) setup.pc args.grants
  have pc : (execute (absorbArgs part) s).pc = callPC base label := by
    rw [args.pc, setup.pc, BitVec.add_assoc, ← BitVec.ofNat_add, absorb_offset, callPC, absorb_caller]
  have sp := (absorb_keeps part s 2#5 (by decide)).trans setup.stack
  obtain ⟨out, events, full, run, entry, body, next, keep⟩ := aead_absorb_call call ran label member
    (absorb_callee mode part) ⟨pc, sp, args.ptr, args.bytes, args.control, args.count, args.pad, aligned,
      fun i w h => (ran.memory_grants _ _).2 (read i w h), away⟩ state
  refine ⟨out, pre, events, full, argumentReplay, run, body, next, ?_, keep, ?_⟩
  swap
  · let inside := enteredCall base label (execute (absorbArgs part) s)
    have head := run.observation
    change events = [.fetch (execute (absorbArgs part) s).pc 4] :: events.tail at head
    rw [pc] at head
    have atBody : inside.pc = routineAddress base .absorb := by
      simp only [inside, enteredCall, label, absorb_callee mode part]
    have src := (enteredCall_reg base label (execute (absorbArgs part) s) 11#5 (by decide)).trans args.bytes
    have dst := (enteredCall_reg base label (execute (absorbArgs part) s) 10#5 (by decide)).trans args.ptr
    have ctrl := (enteredCall_reg base label (execute (absorbArgs part) s) 12#5 (by decide)).trans args.control
    have length : blocksInputCount inside = n := by
      rw [blocksInputCount, blocksCountWord, enteredCall_reg base label (execute (absorbArgs part) s) 12#5 (by decide)]
      exact args.count
    have fit : n < 2 ^ 64 := length ▸ (show blocksInputCount inside < 2 ^ 64 from (blocksCountWord inside).isLt)
    have size : blocksCountWord inside = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      change blocksInputCount inside = _
      rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    exact ⟨inside, out, entry, body, head, atBody, enteredCall_link _ _ _,
      (enteredCall_reg _ _ _ _ (by decide)).trans sp, dst, src, ctrl, size, fit⟩
  have checked : ∀ r ∈ heldRegisters, r ≠ 2#5 → r ≠ 1#5 ∧ r ∉ blocksClobbered := by decide +kernel
  intro r held
  by_cases stack : r = 2#5
  · subst r
    exact run.stack.trans (absorb_keeps part s _ held)
  · exact (blocks_replay_keeps body r (checked r held stack).2).trans
      ((enteredCall_reg _ _ _ _ (checked r held stack).1).trans (absorb_keeps part s r held))

end Crypto.Poly1305.RISCV64
