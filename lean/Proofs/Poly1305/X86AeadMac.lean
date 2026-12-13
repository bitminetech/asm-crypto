import Proofs.Poly1305.X86AeadMacArgs
import Proofs.Poly1305.X86AeadCipher

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.ChaCha20.X86_64 (execute)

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
  | .seal, .associated => 0xb6
  | .seal, .ciphertext => 0xdc
  | .seal, .lengths => 0x102
  | .openPacket, .associated => 0x8f
  | .openPacket, .ciphertext => 0xb5
  | .openPacket, .lengths => 0xdb

def absorbArgs : AbsorbPart → List Instr
  | .associated => aeadAadArgs
  | .ciphertext => aeadDataArgs
  | .lengths => aeadLengthsArgs

def absorbArgsBytes : AbsorbPart → Nat
  | .associated => 33
  | .ciphertext => 33
  | .lengths => 57

def aadAddress {base mode} (call : AeadInvocation base mode) : Word :=
  (aeadPayload (aeadAad call.cpu call.aad).base call.aad).base

def ciphertextAddress {base mode} (call : AeadInvocation base mode) : Word :=
  match mode with
  | .seal => targetAddr call
  | .openPacket => sourceAddr call

def lengthsAddress (s : Cpu) : Word := aeadWorkspace s + 128#64

private theorem absorb_caller (mode : AeadMode) (part : AbsorbPart) :
    (absorbLabel mode part).caller = aeadRoutine mode := by cases mode <;> cases part <;> rfl

private theorem absorb_callee (mode : AeadMode) (part : AbsorbPart) :
    (absorbLabel mode part).callee = .absorb := by cases mode <;> cases part <;> rfl

private theorem absorb_offset (mode : AeadMode) (part : AbsorbPart) :
    absorbArgsOffset mode part + absorbArgsBytes part = (encoding (absorbLabel mode part)).offset := by
  cases mode <;> cases part <;> decide

set_option maxRecDepth 8192 in
theorem absorb_fragment (mode : AeadMode) (part : AbsorbPart) :
    checkFragment (routineInstructions (aeadRoutine mode)) (absorbArgsOffset mode part) (absorbArgs part) = true := by
  cases mode <;> cases part <;> decide +kernel

structure AbsorbSetup {base mode} (call : AeadInvocation base mode) (part : AbsorbPart) (s : Cpu) : Prop where
  pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (absorbArgsOffset mode part)
  live : s.ms = none
  stack : s.regs.get .rsp = aeadWorkspace call.cpu

structure PreparedAbsorb {base mode} (call : AeadInvocation base mode) (part : AbsorbPart) (s : Cpu)
    (source : Word) (n : Nat) : Prop where
  grants : DataGrants call.authority (absorbArgs part) s
  live : (execute (absorbArgs part) s).ms = none
  pc : (execute (absorbArgs part) s).rip = s.rip + BitVec.ofNat 64 (absorbArgsBytes part)
  sp : (execute (absorbArgs part) s).regs.get .rsp = aeadWorkspace call.cpu
  ptr : (execute (absorbArgs part) s).regs.get .rdi = aeadStatePtr call.cpu
  bytes : (execute (absorbArgs part) s).regs.get .rsi = source
  control : (execute (absorbArgs part) s).regs.get .rdx = aeadWorkspace call.cpu
  count : inputCount (execute (absorbArgs part) s) = n
  pad : blocksPadWord (execute (absorbArgs part) s) = 1#64
  registers : ∀ i : Fin 6, (execute (absorbArgs part) s).regs.get (savedReg i) = s.regs.get (savedReg i)

private theorem block_arguments_keeps (s : Cpu) (src : Word) (r : GPR)
    (one : r ≠ .rdi) (two : r ≠ .rsi) (three : r ≠ .rdx) (four : r ≠ .rcx) :
    (blockArguments s src).get r = s.regs.get r := by
  simp only [blockArguments, Regs.get_set_ne _ _ _ _ one.symm, Regs.get_set_ne _ _ _ _ two.symm,
    Regs.get_set_ne _ _ _ _ three.symm, Regs.get_set_ne _ _ _ _ four.symm]

private theorem block_arguments_saved (s : Cpu) (src : Word) (i : Fin 6) :
    (blockArguments s src).get (savedReg i) = s.regs.get (savedReg i) := by
  have all : ∀ i : Fin 6, savedReg i ≠ .rdi ∧ savedReg i ≠ .rsi ∧ savedReg i ≠ .rdx ∧ savedReg i ≠ .rcx := by
    decide +kernel
  exact block_arguments_keeps _ _ _ (all i).1 (all i).2.1 (all i).2.2.1 (all i).2.2.2

set_option maxHeartbeats 4000000 in
theorem prepare_associated {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (setup : AbsorbSetup call .associated s) (aad : s.regs.get .r13 = (aeadAad call.cpu call.aad).base) :
    PreparedAbsorb call .associated s (aadAddress call) call.aad.bytes.size ∧
      (execute aeadAadArgs s).mem = aeadControlMemory s.mem (aeadWorkspace call.cpu) (aadCount s) := by
  obtain ⟨pc, live, memory, register⟩ := aad_args_effect s setup.live
  obtain ⟨src, n⟩ := prior.aad_source call aad
  have registers := fun i => block_arguments_saved s (aadSource s) i
  refine ⟨⟨aead_aad_args_grants call s setup.live aad setup.stack, live, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [memory, setup.stack]⟩
  · rw [absorbArgs, register, block_arguments_keeps _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact setup.stack
  · rw [absorbArgs, register]
    simp [blockArguments, Regs.get_set_ne, setup.stack, aeadStatePtr]
  · rw [absorbArgs, register]
    simpa [blockArguments, Regs.get_set_ne, aadAddress] using src
  · rw [absorbArgs, register]
    simp [blockArguments, setup.stack]
  · change inputCount (execute aeadAadArgs s) = _
    rw [inputCount, blocksCountWord, memory, register]
    simp [blockArguments, aead_control_memory_count, n]
    exact call.aad_count_fits
  · change blocksPadWord (execute aeadAadArgs s) = _
    rw [blocksPadWord, memory, register]
    simp [blockArguments, aead_control_memory_pad]
  · intro i
    rw [absorbArgs, register]
    exact registers i

set_option maxHeartbeats 4000000 in
theorem prepare_ciphertext {base mode} (call : AeadInvocation base mode) {s}
    (setup : AbsorbSetup call .ciphertext s)
    (pointer : cipherSource .openPacket s = ciphertextAddress call) (count : (s.regs.get .r15).toNat = cipherCount call) :
    PreparedAbsorb call .ciphertext s (ciphertextAddress call) (cipherCount call) ∧
      (execute aeadDataArgs s).mem = aeadControlMemory s.mem (aeadWorkspace call.cpu) (s.regs.get .r15) := by
  obtain ⟨pc, live, memory, register⟩ := data_args_effect s setup.live
  refine ⟨⟨aead_data_args_grants call s setup.live setup.stack, live, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [memory, setup.stack]⟩
  · rw [absorbArgs, register, block_arguments_keeps _ _ _ (by decide) (by decide) (by decide) (by decide)]
    exact setup.stack
  · rw [absorbArgs, register]
    simp [blockArguments, Regs.get_set_ne, setup.stack, aeadStatePtr]
  · rw [absorbArgs, register]
    simpa [blockArguments, Regs.get_set_ne] using pointer
  · rw [absorbArgs, register]
    simp [blockArguments, setup.stack]
  · change inputCount (execute aeadDataArgs s) = _
    rw [inputCount, blocksCountWord, memory, register]
    simpa [blockArguments, aead_control_memory_count] using count
  · change blocksPadWord (execute aeadDataArgs s) = _
    rw [blocksPadWord, memory, register]
    simp [blockArguments, aead_control_memory_pad]
  · intro i
    rw [absorbArgs, register]
    exact block_arguments_saved _ _ i

set_option maxHeartbeats 4500000 in
theorem prepare_lengths {base mode} (call : AeadInvocation base mode) {s}
    (setup : AbsorbSetup call .lengths s) (aad : s.regs.get .r13 = (aeadAad call.cpu call.aad).base) :
    PreparedAbsorb call .lengths s (lengthsAddress call.cpu) 16 ∧
      (execute aeadLengthsArgs s).mem = aeadControlMemory
        ((s.mem.writeSize .q (lengthsAddress call.cpu) (aadCount s)).writeSize .q
          (lengthsAddress call.cpu + 8#64) (s.regs.get .r15)) (aeadWorkspace call.cpu) 16#64 := by
  obtain ⟨pc, live, memory, register⟩ := lengths_args_effect s setup.live
  refine ⟨⟨aead_lengths_args_grants call s setup.live aad setup.stack, live, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [absorbArgs, register, block_arguments_keeps _ _ _ (by decide) (by decide) (by decide) (by decide)]
    simpa [Regs.get_set_ne] using setup.stack
  · rw [absorbArgs, register]
    simp [blockArguments, Regs.get_set_ne, setup.stack, aeadStatePtr]
  · rw [absorbArgs, register]
    simp [blockArguments, Regs.get_set_ne, setup.stack, lengthsAddress]
  · rw [absorbArgs, register]
    simp [blockArguments, Regs.get_set_ne, setup.stack]
  · change inputCount (execute aeadLengthsArgs s) = _
    rw [inputCount, blocksCountWord, memory, register]
    simp [blockArguments, Regs.get_set_ne, aead_control_memory_count]
  · change blocksPadWord (execute aeadLengthsArgs s) = _
    rw [blocksPadWord, memory, register]
    simp [blockArguments, Regs.get_set_ne, aead_control_memory_pad]
  · intro i
    rw [absorbArgs, register, block_arguments_saved]
    have different : ∀ i : Fin 6, GPR.rax ≠ savedReg i := by decide +kernel
    exact Regs.get_set_ne _ _ _ _ (different i)
  · rw [memory, setup.stack, lengthsAddress, BitVec.add_assoc]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11500000 in
theorem absorb_prepared {base mode} (call : AeadInvocation base mode) {s first} (part : AbsorbPart)
    (prior : AeadReplay mode base call.authority call.cpu first s) (setup : AbsorbSetup call part s)
    {source n key acc} (args : PreparedAbsorb call part s source n)
    (state : AeadPolyState (byteView (execute (absorbArgs part) s).mem) (aeadStatePtr call.cpu) key acc)
    (read : ∀ i < n, Readable call.authority (source + BitVec.ofNat 64 i))
    (away : ∀ i < n, 80 ≤ (source + BitVec.ofNat 64 i - aeadAbsorbFloor call.cpu).toNat) :
    ∃ out pre body, AeadReplay mode base call.authority call.cpu (first ++ pre ++ body) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        call.authority s (absorbArgs part) pre (execute (absorbArgs part) s) ∧
      ReturnedCall (aeadRoutines mode) base (absorbLabel mode part) call.authority
        (execute (absorbArgs part) s) out body ∧
      BlocksReplay (routineAddress base .absorb) call.authority
        (enteredCall base (absorbLabel mode part) (execute (absorbArgs part) s))
        (blocksPath (inputCount (enteredCall base (absorbLabel mode part) (execute (absorbArgs part) s)))) body.tail out ∧
      AeadPolyState (byteView out.mem) (aeadStatePtr call.cpu) key
        (nativeAbsorb (initWord key 3).toNat (initWord key 4).toNat acc
          (messageChunks (messageAt (byteView (execute (absorbArgs part) s).mem) source n)) true) ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (∀ p, 80 ≤ (p - aeadAbsorbFloor call.cpu).toNat → 24 ≤ (p - aeadStatePtr call.cpu).toNat →
        out.mem.read p = (execute (absorbArgs part) s).mem.read p) ∧
      AbsorbCallTrace base (absorbLabel mode part) (aeadWorkspace call.cpu) (aeadStatePtr call.cpu) source n body := by
  let label := absorbLabel mode part
  have member : (absorbLabel mode part).caller ∈ aeadRoutines mode := by
    rw [absorb_caller]
    simp [aeadRoutines]
  obtain ⟨pre, ran, argumentReplay⟩ := prior.fragment call (absorb_fragment mode part) setup.pc args.grants args.live
  have pc : (execute (absorbArgs part) s).rip = callPC base label := by
    rw [args.pc, setup.pc, BitVec.add_assoc, ← BitVec.ofNat_add, absorb_offset, callPC, absorb_caller]
  obtain ⟨out, events, full, run, body, next, keep, trace⟩ := aead_absorb_call call ran label member
    (absorb_callee mode part) ⟨pc, args.live, args.sp, args.ptr, args.bytes, args.control, args.count, args.pad, read, away⟩ state
  exact ⟨out, pre, events, full, argumentReplay, run, body, next, fun i => (run.saved i).trans (args.registers i), keep, trace⟩

end Crypto.Poly1305.X86_64
