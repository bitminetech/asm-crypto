import Proofs.Poly1305.RISCV64AeadCipher
import Proofs.Poly1305.RISCV64AeadInput

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ChaCha20 (readBytes buffer)
open Crypto.ChaCha20.RISCV64 (XorResult XorEntry runXor)
open Crypto.Reference (sealedCiphertext)

def cipherArgs (mode : AeadMode) : List Op :=
  match mode with
  | .seal => sealCipherArgs
  | .openPacket => openCipherArgs

def cipherArgsOffset : AeadMode → Nat
  | .seal => 0x54
  | .openPacket => 0xcc

def cipherTraceRegisters {base mode} (call : AeadInvocation base mode) : List (Reg × Word) :=
  match mode with
  | .seal => [(19#5, (aeadText call.cpu call.text).base)]
  | .openPacket => []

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
    dataEvents sealCipherArgs s = [.read (s.reg 19#5 + 8#64) .double] := by
  simp (config := {decide := true}) [sealCipherArgs, dataEvents, scalar, loadImmediate, moveReg, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step]

private theorem cipher_args_grants {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (ready : GateArguments call s) :
    DataGrants (cipherArgs mode) s := by
  cases mode
  · change DataGrants sealCipherArgs s
    apply data_grants_of_events
    rw [seal_cipher_accesses]
    intro a present
    obtain rfl := List.mem_singleton.mp present
    exact prior.text_offset_read call ready
  · repeat' first | exact True.intro | exact rfl | constructor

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
      XorEntry (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s)) ∧
      Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20)
        (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))
        (Crypto.ChaCha20.RISCV64.xorPath (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))) body.tail out ∧
      out.pc = resume base (cipherLabel mode) ∧ GateArguments call out ∧ out.reg 22#5 = s.reg 22#5 ∧
      out.reg 23#5 = ciphertextAddress call ∧
      Crypto.Reference.chacha20Xor call.key 1 call.nonce (cipherInputBytes mode call.text.bytes) =
        .ok (buffer out.mem (targetAddr call) (cipherCount call)) ∧
      (∀ p, 272 ≤ (p - (aeadStack call.cpu).base).toNat → cipherCount call ≤ (p - targetAddr call).toNat →
        out.mem.cells p = s.mem.cells p) ∧
      FragmentTrace (cipherArgs mode) (routineAddress base (aeadRoutine mode) +
        BitVec.ofNat 64 (cipherArgsOffset mode)) (cipherTraceRegisters call) args ∧
      CipherCallTrace base (cipherLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base
        (aeadNonce call.cpu).base (sourceAddr call) (targetAddr call) (cipherCount call) body := by
  let ready := execute (cipherArgs mode) s
  let label := cipherLabel mode
  let inside := enteredCall base label ready
  obtain ⟨args, front, proof⟩ := prior.fragment call (cipher_args_checked mode) pc (cipher_args_grants call prior arguments)
  have length : (s.reg 22#5).toNat = cipherCount call := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
  have preserved (r : Reg) (member : r ∈ argumentRegisters ++ [22#5]) : ready.reg r = s.reg r := by
    have verified (mode : AeadMode) : (argumentRegisters ++ [22#5]).all
        (fun r => (cipherArgs mode).all (fun op => !(op.target == some r))) = true := by cases mode <;> decide +kernel
    exact execute_keeps_register _ _ _ (List.all_eq_true.mp (verified mode) r member)
  have sp : ready.reg 2#5 = aeadWorkspace call.cpu :=
    (preserved 2#5 (by decide)).trans arguments.stack
  have data : ready.mem = s.mem ∧ AeadCipherOperands call ready ∧ ready.reg 23#5 = ciphertextAddress call := by
    cases mode
    · obtain ⟨next, memory, key, nonce, counter, src, target, size, ciphertext⟩ := seal_cipher_args_effect s
      have start : ready.pc = callPC base label := by
        change ready.pc = _ at next
        rw [next, pc, BitVec.add_assoc]
        rfl
      have dst : cipherOutput s = targetAddr call := by rw [cipherOutput, arguments.output, targetAddr]
      exact ⟨memory, ⟨start, sp, key.trans arguments.key, nonce.trans arguments.nonce, counter,
        src.trans (prior.text_source call arguments.text), target.trans dst, (congrArg BitVec.toNat size).trans length⟩,
        ciphertext.trans dst⟩
    · obtain ⟨next, memory, key, nonce, counter, src, target, size⟩ := open_cipher_args_effect s
      have start : ready.pc = callPC base label := by
        change ready.pc = _ at next
        rw [next, pc, BitVec.add_assoc]
        rfl
      have dst : cipherOutput s = targetAddr call := by rw [cipherOutput, arguments.output, targetAddr]
      have ptr : ready.reg 23#5 = s.reg 23#5 := execute_keeps_register _ _ _ (by decide)
      exact ⟨memory, ⟨start, sp, key.trans arguments.key, nonce.trans arguments.nonce, counter, src.trans (record rfl),
        target.trans dst, (congrArg BitVec.toNat size).trans length⟩, ptr.trans (record rfl)⟩
  obtain ⟨mem, inputs, recorded⟩ := data
  obtain ⟨body, replay, checked, entry, result, returned, stacked, observed⟩ := aead_cipher_call call front inputs capacity
  have member : label.caller ∈ aeadRoutines mode := by
    cases mode <;> simp [label, cipherLabel, CallLabel.caller, aeadRoutines, aeadRoutine]
  have callee : label.callee ∈ aeadRoutines mode := by
    cases mode <;> simp [label, cipherLabel, CallLabel.callee, aeadRoutines]
  have site := front.callReady call rfl label member callee inputs.pc
  have entered : AeadReplay mode base call.cpu (first ++ args ++ [(callInstruction label).accesses ready]) inside :=
    front.append (.poly (site.start member))
  have reg (r : Reg) (different : r ≠ 1#5) : inside.reg r = ready.reg r :=
    enteredCall_reg _ _ _ _ different
  have key := (reg 10#5 (by decide)).trans inputs.key
  have nonce := (reg 11#5 (by decide)).trans inputs.nonce
  have ctr := (reg 12#5 (by decide)).trans inputs.counter
  have src := (reg 13#5 (by decide)).trans inputs.input
  have dst := (reg 14#5 (by decide)).trans inputs.output
  have n : (inside.reg 15#5).toNat = cipherCount call :=
    (congrArg BitVec.toNat (reg 15#5 (by decide))).trans inputs.count
  have keyBytes : readBytes inside.mem (aeadKey call.cpu).base 32 = call.key := by
    rw [← call.keyEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadKey call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  have nonceBytes : readBytes inside.mem (aeadNonce call.cpu).base 12 = call.nonce := by
    rw [← call.nonceEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadNonce call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  change XorResult inside (runXor inside) at result
  have output := result.reference
  rw [key, nonce, ctr, src, dst, n, keyBytes, nonceBytes, entered.cipher_bytes call] at output
  have held (i : Fin 13) (notLink : (frameSlot i.val).register ≠ 1#5) :
      (runXor inside).reg (frameSlot i.val).register = ready.reg (frameSlot i.val).register :=
    (result.saved i).trans (reg _ notLink)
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
  · intro p frame away
    have stack : inside.reg 2#5 - 272#64 = (aeadStack call.cpu).base := by
      rw [reg 2#5 (by decide), sp, aead_workspace, BitVec.add_sub_cancel]
    have exterior := result.exterior p (stack.symm ▸ frame) (by rwa [n, dst])
    have same : inside.mem = ready.mem := rfl
    rw [exterior, same, mem]
  · apply FragmentTrace.of_replay proof pc
    intro pair member
    cases mode
    · obtain rfl := List.mem_singleton.mp member
      exact arguments.text
    · contradiction
  · have atXor : inside.pc = routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset := by
      rw [show inside.pc = routineAddress base label.callee from rfl]
      cases mode <;> exact chacha_addresses base
    have even := (call.codeGrants .chaCha20 (by simp [aeadRoutines])).align
    have countWord : inside.reg 15#5 = BitVec.ofNat 64 (cipherCount call) := by
      apply BitVec.eq_of_toNat_eq
      rw [n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
    exact ⟨inside, runXor inside, checked, observed, entry, atXor, even, enteredCall_link _ _ _,
      (reg 2#5 (by decide)).trans sp, key, nonce, src, dst, countWord, cipher_count_fits call⟩

end Crypto.Poly1305.RISCV64
