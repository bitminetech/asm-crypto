import Proofs.Poly1305.RISCV64AeadCipher
import Proofs.Poly1305.RISCV64AeadInput

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ARM64.Imported (caller_region_contains_offset write32_cells_outside write64_cells_outside read32_of_cells read32_write32 canRead_write32)
open Crypto.HMACSHA256.RISCV64 (frameSlot setPC)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.ChaCha20 (readBytes buffer)
open Crypto.ChaCha20.RISCV64 (XorResult XorEntry runXor xorBufferState xorBufferState_reg xorCounterAddress xorCountAddress xorWholePath)
open Crypto.Reference (sealedCiphertext)

def cipherArgs (mode : AeadMode) : List Op :=
  match mode with
  | .seal => sealCipherArgs
  | .openPacket => openCipherArgs

def cipherArgsOffset : AeadMode → Nat
  | .seal => 0x56
  | .openPacket => 0xe0

def cipherTraceRegisters {base mode} (call : AeadInvocation base mode) : List (Reg × Word) :=
  match mode with
  | .seal => [(19#5, (aeadText call.cpu call.text).base), (2#5, aeadWorkspace call.cpu)]
  | .openPacket => [(2#5, aeadWorkspace call.cpu)]

def cipherInputBytes (mode : AeadMode) (text : ByteArray) : ByteArray :=
  match mode with
  | .seal => text
  | .openPacket => sealedCiphertext text

theorem cipher_count_fits {base mode} (call : AeadInvocation base mode) : cipherCount call < 2 ^ 64 := by
  have n := call.counter
  change cipherCount call ≤ (2 ^ 32 - 1) * 64 at n
  omega

theorem AeadReplay.cipher_bytes {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) :
    buffer s.mem (sourceAddr call) (cipherCount call) = cipherInputBytes mode call.text.bytes := by
  have data := encoded_payload_data (prior.text_encoding call)
  change messageAt s.mem (sourceAddr call) call.text.bytes.size = call.text.bytes at data
  cases mode
  · exact data
  · have cut := congrArg (fun b : ByteArray => b.extract 0 (call.text.bytes.size - 16)) data
    dsimp only at cut
    rw [messageAt_extract, Nat.min_eq_left (Nat.sub_le ..), Nat.sub_zero] at cut
    have normalized : sourceAddr call + BitVec.ofNat 64 0 = sourceAddr call := BitVec.add_zero _
    rw [normalized] at cut
    exact cut

theorem AeadReplay.text_offset_read {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (ready : GateArguments call s) :
    (Access.read (s.reg 19#5 + 8#64) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, ready.text]
  refine ⟨aligned_add _ 8#64 call.textAlign (by decide), (prior.memory_grants _ _).2 ?_⟩
  exact call.header_read _ (by simp [aeadReads, aeadText]) call.text_header 8 (by change 8 + 8 ≤ 24; decide)

private theorem seal_cipher_accesses (s : CPU) :
    dataEvents sealCipherArgs s = [.write (s.reg 2#5 + 128#64) .word,
      .read (s.reg 19#5 + 8#64) .double, .write (s.reg 2#5 + 136#64) .double] := by
  simp (config := {decide := true}) [sealCipherArgs, dataEvents, scalar, loadImmediate, moveReg, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step]

private theorem open_cipher_accesses (s : CPU) :
    dataEvents openCipherArgs s = [.write (s.reg 2#5 + 128#64) .word, .write (s.reg 2#5 + 136#64) .double] := by
  simp (config := {decide := true}) [openCipherArgs, dataEvents, scalar, loadImmediate, moveReg, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step]

private theorem cipher_args_grants {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (ready : GateArguments call s) :
    DataGrants (cipherArgs mode) s := by
  have counter : (Access.write (s.reg 2#5 + 128#64) .word).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, ready.stack]
    refine ⟨?_, ?_⟩
    · have h := aligned_add _ 128#64 (aead_workspace_aligned call) (by decide)
      omega
    · rw [(prior.memory_grants _ _).1, aead_workspace, BitVec.add_assoc]
      exact call.stack_canWrite 400 4 (by decide)
  have count : (Access.write (s.reg 2#5 + 136#64) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, ready.stack]
    refine ⟨aligned_add _ 136#64 (aead_workspace_aligned call) (by decide), ?_⟩
    rw [(prior.memory_grants _ _).1, aead_workspace, BitVec.add_assoc]
    exact call.stack_canWrite 408 8 (by decide)
  cases mode
  · change DataGrants sealCipherArgs s
    apply data_grants_of_events
    rw [seal_cipher_accesses]
    intro a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact counter
    · exact prior.text_offset_read call ready
    · exact count
  · change DataGrants openCipherArgs s
    apply data_grants_of_events
    rw [open_cipher_accesses]
    intro a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact counter
    · exact count

private theorem counter_store_preserves_header {base mode} (call : AeadInvocation base mode) {s}
    (ready : GateArguments call s) :
    (s.mem.write32 (s.reg 2#5 + 128#64) 1#32).read64 (s.reg 19#5 + 8#64) =
      s.mem.read64 (s.reg 19#5 + 8#64) := by
  apply read64_eq_of_cells
  intro i
  rw [ready.stack, ready.text, aead_workspace, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply write32_cells_outside
  have member : aeadText call.cpu call.text ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have inside := caller_region_contains_offset _ (call.extent _ member) (8 + i.val) (by
    have header := call.textLayout.1
    have full := call.textLayout.2.2.1
    have fit := i.isLt
    change 8 + i.val < call.text.size
    omega)
  rw [BitVec.ofNat_add] at inside
  have apart : ¬(aeadStack call.cpu).Contains _ := fun clash => call.stackInputs _ member _ ⟨clash, inside⟩
  exact (by decide : 4 ≤ 544 - 400).trans (call.stack_distance _ 400 (by decide) apart)

private theorem xorSlotDelta (sp i : Word) :
    sp + 128#64 + i - (sp + 136#64) = i - 8#64 := by
  have bytes : (128#64 : Word) + -(136#64) = -(8#64) := by decide
  rw [← BitVec.sub_sub, BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.add_comm 128#64]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, bytes]

set_option maxHeartbeats 3500000 in
private theorem marshalled_counter (s : CPU) :
    (xorArgsMemory s).read32 (s.reg 2#5 + 128#64) = 1#32 := by
  unfold xorArgsMemory
  trans (s.mem.write32 (s.reg 2#5 + 128#64) 1#32).read32 (s.reg 2#5 + 128#64)
  · apply read32_of_cells
    intro i
    apply write64_cells_outside
    rw [xorSlotDelta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have fit := i.isLt
    rw [Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    change 8 ≤ (2 ^ 64 - 8 + i.val) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact read32_write32 _ _ _

private theorem marshalled_count (s : CPU) :
    (xorArgsMemory s).read64 (s.reg 2#5 + 136#64) = s.reg 22#5 := by
  unfold xorArgsMemory
  simpa [writeWords] using writeWords_word _ _ (fun _ => s.reg 22#5) 1 0 (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem cipher_args_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (cipherArgsOffset mode) (cipherArgs mode) = true := by
  cases mode <;> decide +kernel

attribute [local irreducible] runXor execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18500000 in
theorem aead_run_cipher {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (cipherArgsOffset mode))
    (arguments : GateArguments call s) (count : s.reg 22#5 = BitVec.ofNat 64 (cipherCount call))
    (record : mode = .openPacket → s.reg 23#5 = sourceAddr call)
    (capacity : mode.required call.text.bytes ≤ call.capacity) :
    ∃ out args body, AeadReplay mode base call.cpu (first ++ args ++ body) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        s (cipherArgs mode) args (execute (cipherArgs mode) s) ∧
      XorEntry (xorBufferState (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))) ∧
      Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20)
        (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))
        (xorWholePath (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))) body.tail out ∧
      out.pc = resume base (cipherLabel mode) ∧ GateArguments call out ∧ out.reg 22#5 = s.reg 22#5 ∧
      out.reg 23#5 = ciphertextAddress call ∧
      Crypto.Reference.chacha20Xor call.key 1 call.nonce (cipherInputBytes mode call.text.bytes) =
        .ok (buffer out.mem (targetAddr call) (cipherCount call)) ∧
      (∀ p, 272 ≤ (p - (aeadStack call.cpu).base).toNat →
         ((p - (aeadStack call.cpu).base).toNat < 400 ∨ 416 ≤ (p - (aeadStack call.cpu).base).toNat) → cipherCount call ≤ (p - targetAddr call).toNat →
        out.mem.cells p = s.mem.cells p) ∧
      FragmentTrace (cipherArgs mode) (routineAddress base (aeadRoutine mode) +
        BitVec.ofNat 64 (cipherArgsOffset mode)) (cipherTraceRegisters call) args ∧
      CipherCallTrace base (cipherLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base
        (aeadNonce call.cpu).base (sourceAddr call) (targetAddr call) (cipherCount call) body := by
  let ready := execute (cipherArgs mode) s
  let label := cipherLabel mode
  let called := enteredCall base label ready
  let inside := xorBufferState called
  obtain ⟨args, front, proof⟩ := prior.fragment call (cipher_args_checked mode) pc (cipher_args_grants call prior arguments)
  have length : (s.reg 22#5).toNat = cipherCount call := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
  have preserved (r : Reg) (member : r ∈ argumentRegisters ++ [22#5]) : ready.reg r = s.reg r := by
    have verified (mode : AeadMode) : (argumentRegisters ++ [22#5]).all
        (fun r => (cipherArgs mode).all (fun op => !(op.target == some r))) = true := by cases mode <;> decide +kernel
    exact execute_keeps_register _ _ _ (List.all_eq_true.mp (verified mode) r member)
  have sp : ready.reg 2#5 = aeadWorkspace call.cpu :=
    (preserved 2#5 (by decide)).trans arguments.stack
  have data : ready.mem = xorArgsMemory s ∧ AeadCipherOperands call ready ∧ ready.reg 23#5 = ciphertextAddress call := by
    cases mode
    · obtain ⟨next, memory, key, nonce, counter, src, size, target, ciphertext⟩ := seal_cipher_args_effect s (counter_store_preserves_header call arguments)
      change ready.mem = _ at memory
      change ready.reg 12#5 = _ at counter
      change ready.reg 14#5 = _ at size
      have start : ready.pc = callPC base label := by
        change ready.pc = _ at next
        rw [next, pc, BitVec.add_assoc]
        rfl
      have dst : cipherOutput s = targetAddr call := by rw [cipherOutput, arguments.output, targetAddr]
      exact ⟨memory, ⟨start, sp, key.trans arguments.key, nonce.trans arguments.nonce, by rw [counter, arguments.stack], by rw [counter, memory, marshalled_counter],
        src.trans (prior.text_source call arguments.text), target.trans dst, by rw [size, arguments.stack],
        by rw [size, memory, marshalled_count, length]⟩,
        ciphertext.trans dst⟩
    · obtain ⟨next, memory, key, nonce, counter, src, size, target⟩ := open_cipher_args_effect s
      change ready.mem = _ at memory
      change ready.reg 12#5 = _ at counter
      change ready.reg 14#5 = _ at size
      have start : ready.pc = callPC base label := by
        change ready.pc = _ at next
        rw [next, pc, BitVec.add_assoc]
        rfl
      have dst : cipherOutput s = targetAddr call := by rw [cipherOutput, arguments.output, targetAddr]
      have ptr : ready.reg 23#5 = s.reg 23#5 := execute_keeps_register _ _ _ (by decide)
      exact ⟨memory, ⟨start, sp, key.trans arguments.key, nonce.trans arguments.nonce, by rw [counter, arguments.stack],
        by rw [counter, memory, marshalled_counter], src.trans (record rfl), target.trans dst,
        by rw [size, arguments.stack], by rw [size, memory, marshalled_count, length]⟩, ptr.trans (record rfl)⟩
  obtain ⟨mem, inputs, recorded⟩ := data
  obtain ⟨body, replay, checked, entry, result, returned, stacked, observed⟩ := aead_cipher_call call front inputs capacity
  have member : label.caller ∈ aeadRoutines mode := by
    cases mode <;> simp [label, cipherLabel, CallLabel.caller, aeadRoutines, aeadRoutine]
  have callee : label.callee ∈ aeadRoutines mode := by
    cases mode <;> simp [label, cipherLabel, CallLabel.callee, aeadRoutines]
  have site := front.callReady call rfl label member callee inputs.pc
  have entered : AeadReplay mode base call.cpu (first ++ args ++ [(callInstruction label).accesses ready]) called :=
    front.append (.poly (site.start member))
  have raw (r : Reg) (different : r ≠ 1#5) : called.reg r = ready.reg r :=
    enteredCall_reg _ _ _ _ different
  have reg (r : Reg) (link : r ≠ 1#5) (tmp : r ≠ 5#5) (ctr : r ≠ 12#5) (count : r ≠ 14#5) (dst : r ≠ 15#5) :
      inside.reg r = ready.reg r := by
    exact (xorBufferState_reg called r tmp ctr count dst).trans (raw r link)
  have key := (reg 10#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs.key
  have nonce := (reg 11#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs.nonce
  have ctr : inside.reg 12#5 = 1#64 := by
    have load : called.mem.read32 (xorCounterAddress called) = 1#32 := by
      change ready.mem.read32 (called.reg 12#5) = 1#32
      rw [raw _ (by decide), inputs.counterWord]
    simp (config := {decide := true}) [inside, xorBufferState, setPC, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set, load]
  have src := (reg 13#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs.input
  have dst : inside.reg 14#5 = targetAddr call := by
    simpa (config := {decide := true}) [inside, xorBufferState, setPC, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using (raw _ (by decide)).trans inputs.output
  have n : (inside.reg 15#5).toNat = cipherCount call := by
    have load : (called.mem.read64 (xorCountAddress called)).toNat = cipherCount call := by
      change (ready.mem.read64 (called.reg 14#5)).toNat = _
      rw [raw _ (by decide), inputs.countWord]
    simpa (config := {decide := true}) [inside, xorBufferState, setPC, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using load
  have keyBytes : readBytes inside.mem (aeadKey call.cpu).base 32 = call.key := by
    rw [← call.keyEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadKey call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    change (readBytes called.mem _ _)[i] = _
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  have nonceBytes : readBytes inside.mem (aeadNonce call.cpu).base 12 = call.nonce := by
    rw [← call.nonceEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadNonce call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    change (readBytes called.mem _ _)[i] = _
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  change XorResult inside (runXor inside) at result
  have output := result.reference
  rw [key, nonce, ctr, src, dst, n, keyBytes, nonceBytes, show inside.mem = called.mem from rfl, entered.cipher_bytes call] at output
  have held (i : Fin 13) (notLink : (frameSlot i.val).register ≠ 1#5) :
      (runXor inside).reg (frameSlot i.val).register = ready.reg (frameSlot i.val).register := by
    have fixed : ∀ j : Fin 13, (frameSlot j.val).register ≠ 5#5 ∧ (frameSlot j.val).register ≠ 12#5 ∧
        (frameSlot j.val).register ≠ 14#5 ∧ (frameSlot j.val).register ≠ 15#5 := by decide +kernel
    exact (result.saved i).trans (reg _ notLink (fixed i).1 (fixed i).2.1 (fixed i).2.2.1 (fixed i).2.2.2)
  have after : GateArguments call (runXor inside) := by
    refine ⟨stacked, ?_, ?_, ?_, ?_, ?_⟩
    · exact (held ⟨2, by decide⟩ (by decide)).trans ((preserved 9#5 (by decide)).trans arguments.key)
    · exact (held ⟨3, by decide⟩ (by decide)).trans ((preserved 18#5 (by decide)).trans arguments.nonce)
    · exact (held ⟨4, by decide⟩ (by decide)).trans ((preserved 19#5 (by decide)).trans arguments.text)
    · exact (held ⟨5, by decide⟩ (by decide)).trans ((preserved 20#5 (by decide)).trans arguments.aad)
    · exact (held ⟨6, by decide⟩ (by decide)).trans ((preserved 21#5 (by decide)).trans arguments.output)
  refine ⟨_, args, body, replay, proof, entry, checked, returned, after,
    (held ⟨7, by decide⟩ (by decide)).trans (preserved 22#5 (by decide)),
    (held ⟨8, by decide⟩ (by decide)).trans recorded, output, ?_, ?_, ?_⟩
  · intro p frame scratch away
    have stack : inside.reg 2#5 - 272#64 = (aeadStack call.cpu).base := by
      rw [reg 2#5 (by decide) (by decide) (by decide) (by decide) (by decide), sp, aead_workspace, BitVec.add_sub_cancel]
    have exterior := result.exterior p (stack.symm ▸ frame) (by rwa [n, dst])
    have same : inside.mem = ready.mem := rfl
    rw [exterior, same, mem, xorArgsMemory, arguments.stack, aead_workspace, BitVec.add_assoc, BitVec.add_assoc]
    have off (i : Nat) (range : 400 ≤ i ∧ i ≤ 408) :
        8 ≤ (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 i)).toNat := by
      rcases scratch with below | above
      · rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
        have safe : 2 ^ 64 - i + (p - (aeadStack call.cpu).base).toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt safe]
        omega
      · have dist := copy_offset_distance p (aeadStack call.cpu).base i (by omega)
        rw [dist]
        omega
    rw [write64_cells_outside, write32_cells_outside]
    · exact (by decide : 4 ≤ 8).trans (off 400 (by decide))
    · exact off 408 (by decide)
  · apply FragmentTrace.of_replay proof pc
    intro pair member
    cases mode
    · simp only [cipherTraceRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact arguments.text
      · exact arguments.stack
    · obtain rfl := List.mem_singleton.mp member
      exact arguments.stack
  · have atXor : called.pc = routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset := by
      rw [show called.pc = routineAddress base label.callee from rfl]
      cases mode <;> exact chacha_addresses base
    have even := (call.codeGrants .chaCha20 (by simp [aeadRoutines])).align
    have countWord : inside.reg 15#5 = BitVec.ofNat 64 (cipherCount call) := by
      apply BitVec.eq_of_toNat_eq
      rw [n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
    have link : inside.reg 1#5 = resume base label := by
      exact (xorBufferState_reg called _ (by decide) (by decide) (by decide) (by decide)).trans
        (enteredCall_link base label ready)
    exact ⟨called, runXor inside, checked, observed, entry, atXor,
      (raw _ (by decide)).trans inputs.counter, (raw _ (by decide)).trans inputs.count,
      even, link, (reg 2#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp,
      key, nonce, src, dst, countWord, cipher_count_fits call⟩

end Crypto.Poly1305.RISCV64
