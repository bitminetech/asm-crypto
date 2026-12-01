import Proofs.Poly1305.X86AeadCipher
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 byteView_write64 savedReg)
open Crypto.ChaCha20 (readBytes buffer)
open Crypto.ChaCha20.X86_64 (execute runXor XorResult XorEntry)
open Crypto.Reference (sealedCiphertext)

def cipherArgsOffset : AeadMode → Nat
  | .seal => 0x5f
  | .openPacket => 0x123

def cipherTraceData {base mode} (call : AeadInvocation base mode) : List DataAccess :=
  [readWord (match mode with
    | .seal => (aeadText call.cpu call.text).base + 8#64
    | .openPacket => aeadWorkspace call.cpu + 160#64)]

def inputBytes (mode : AeadMode) (text : ByteArray) : ByteArray :=
  match mode with
  | .seal => text
  | .openPacket => sealedCiphertext text

def inputRegisters {base mode} (call : AeadInvocation base mode) (s : Cpu) : Prop :=
  s.regs.get .rbx = (aeadKey call.cpu).base ∧
  s.regs.get .rbp = (aeadNonce call.cpu).base ∧
  s.regs.get .r12 = (aeadText call.cpu call.text).base ∧
  s.regs.get .r13 = (aeadAad call.cpu call.aad).base ∧
  s.regs.get .r14 = (aeadOutput call.cpu call.capacity).base ∧
  s.regs.get .r15 = BitVec.ofNat 64 (cipherCount call)

theorem inputRegisters.preserved {base mode} {call : AeadInvocation base mode} {s t : Cpu}
    (before : inputRegisters call s) (after : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)) :
    inputRegisters call t :=
  ⟨(after ⟨0, by decide⟩).trans before.1, (after ⟨1, by decide⟩).trans before.2.1,
    (after ⟨2, by decide⟩).trans before.2.2.1, (after ⟨3, by decide⟩).trans before.2.2.2.1,
    (after ⟨4, by decide⟩).trans before.2.2.2.2.1, (after ⟨5, by decide⟩).trans before.2.2.2.2.2⟩

theorem cipher_count_fits {base mode} (call : AeadInvocation base mode) : cipherCount call < 2 ^ 64 := by
  have n := call.counter
  change cipherCount call ≤ (2 ^ 32 - 1) * 64 at n
  omega

theorem AeadReplay.cipher_bytes {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) :
    buffer (byteView s.mem) (sourceAddr call) (cipherCount call) = inputBytes mode call.text.bytes := by
  have data := encoded_payload_data (prior.text_encoding call)
  change messageAt (byteView s.mem) (sourceAddr call) call.text.bytes.size = call.text.bytes at data
  cases mode
  · exact data
  · have cut := congrArg (fun b : ByteArray => b.extract 0 (call.text.bytes.size - 16)) data
    dsimp only at cut
    rw [messageAt_extract, Nat.min_eq_left (Nat.sub_le ..), Nat.sub_zero] at cut
    have normalized : sourceAddr call + BitVec.ofNat 64 0 = sourceAddr call := BitVec.add_zero _
    rw [normalized] at cut
    exact cut

private theorem cipher_args_accesses (mode : AeadMode) (s : Cpu) (running : s.ms = none) :
    dataEvents (cipherArgs mode) s = some [readWord (match mode with
      | .seal => s.regs.get .r12 + 8#64
      | .openPacket => s.regs.get .rsp + 160#64)] := by
  cases mode <;> simp only [cipherArgs, sealCipherArgs, openCipherArgs, dataEvents, lea_word_accesses, load_word_accesses,
    move_accesses, immediate_accesses, add_reg_accesses, Option.bind_some, Option.map_some, List.nil_append,
    List.append_nil, List.cons_append]
  all_goals
    simp (config := {decide := true}) [move_effect, immediate_effect, Regs.get_set_ne, running, Value.trunc, Size.mask]

private theorem cipher_args_grants {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu) (regs : inputRegisters call s) :
    DataGrants call.authority (cipherArgs mode) s := by
  apply data_grants_of_events (cipher_args_accesses mode s live)
  intro access member
  obtain rfl := List.mem_singleton.mp member
  apply word_read_permitted
  cases mode
  · intro i hi
    change Readable call.authority (s.regs.get .r12 + 8#64 + BitVec.ofNat 64 i)
    rw [regs.2.2.1]
    exact call.header_read _ (by simp [aeadReads, aeadText]) call.text_header 8 (by change 8 + 8 ≤ 24; decide) i hi
  · intro i hi
    change Readable call.authority (s.regs.get .rsp + 160#64 + BitVec.ofNat 64 i)
    rw [stack, aead_workspace, BitVec.add_assoc (aeadStack call.cpu).base 136#64 160#64]
    change Readable call.authority ((aeadStack call.cpu).base + 296#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_read (296 + i) (by omega)

set_option maxRecDepth 8192 in
theorem cipher_args_checked (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (cipherArgsOffset mode) (cipherArgs mode) = true := by
  cases mode <;> decide +kernel

attribute [local irreducible] execute runXor

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15500000 in
theorem aead_run_cipher {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (pc : s.rip = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (cipherArgsOffset mode))
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu)
    (registers : inputRegisters call s)
    (record : mode = .openPacket → cipherSource .openPacket s = sourceAddr call)
    (capacity : mode.required call.text.bytes ≤ call.capacity) :
    ∃ out args body, AeadReplay mode base call.authority call.cpu (first ++ args ++ body) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        call.authority s (cipherArgs mode) args (execute (cipherArgs mode) s) ∧
      XorEntry (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s)) ∧
      Crypto.ChaCha20.X86_64.LinkedReplay (routineAddress base .chaCha20) call.authority
        (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))
        (Crypto.ChaCha20.X86_64.xorPath (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))) body.tail out ∧
      out.rip = resume base (cipherLabel mode) ∧ out.ms = none ∧ out.regs.get .rsp = aeadWorkspace call.cpu ∧
      inputRegisters call out ∧
      Crypto.Reference.chacha20Xor call.key 1 call.nonce (inputBytes mode call.text.bytes) =
        .ok (buffer (byteView out.mem) (targetAddr call) (cipherCount call)) ∧
      (∀ p, 136 ≤ (p - (aeadStack call.cpu).base).toNat → cipherCount call ≤ (p - targetAddr call).toNat →
        out.mem.read p = s.mem.read p) ∧
      FragmentTrace (cipherArgs mode) (routineAddress base (aeadRoutine mode) +
        BitVec.ofNat 64 (cipherArgsOffset mode)) (cipherTraceData call) args ∧
      CipherCallTrace base (cipherLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base
        (aeadNonce call.cpu).base (sourceAddr call) (targetAddr call) (cipherCount call) body := by
  let ready := execute (cipherArgs mode) s
  let label := cipherLabel mode
  let inside := enteredCall base label ready
  obtain ⟨whereTo, nextLive, memory, regs⟩ := cipher_args_effect mode s live
  change ready.rip = _ at whereTo
  change ready.mem = s.mem at memory
  change ready.regs = _ at regs
  obtain ⟨args, front, proof⟩ := prior.fragment call (cipher_args_checked mode) pc
    (cipher_args_grants call s live stack registers) nextLive
  have source : cipherSource mode s = sourceAddr call := by
    cases mode
    · exact prior.seal_source call registers.2.2.1
    · exact record rfl
  have count : (s.regs.get .r15).toNat = cipherCount call := by
    rw [registers.2.2.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
  have sp : ready.regs.get .rsp = aeadWorkspace call.cpu := by rw [regs]; simpa [Regs.get_set_ne] using stack
  have inputs : AeadCipherOperands call ready := by
    refine ⟨?_, nextLive, sp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [whereTo, pc, BitVec.add_assoc]
      cases mode <;> rfl
    · rw [regs]; simpa [Regs.get_set_ne] using registers.1
    · rw [regs]; simpa [Regs.get_set_ne] using registers.2.1
    · rw [regs]; simp [Regs.get_set_ne]
    · rw [regs]; simpa [Regs.get_set_ne] using source
    · rw [regs]; simp [Regs.get_set_ne, registers.2.2.2.2.1, targetAddr]
    · rw [regs]; simpa [Regs.get_set_ne] using count
  obtain ⟨body, replay, checked, entry, result, returned, stacked, saved, observed⟩ := aead_cipher_call call front inputs capacity
  have keep (i : Fin 6) : ready.regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have checked : ∀ j : Fin 6, GPR.rdi ≠ savedReg j ∧ GPR.rsi ≠ savedReg j ∧ GPR.rdx ≠ savedReg j ∧
        GPR.rcx ≠ savedReg j ∧ GPR.r8 ≠ savedReg j ∧ GPR.r9 ≠ savedReg j := by decide +kernel
    obtain ⟨a, b, c, d, e, f⟩ := checked i
    rw [regs, Regs.get_set_ne _ _ _ _ f, Regs.get_set_ne _ _ _ _ e, Regs.get_set_ne _ _ _ _ d,
      Regs.get_set_ne _ _ _ _ c, Regs.get_set_ne _ _ _ _ b, Regs.get_set_ne _ _ _ _ a]
  have member : label.caller ∈ aeadRoutines mode := by
    cases mode <;> simp [label, cipherLabel, CallLabel.caller, aeadRoutines, aeadRoutine]
  have callee : label.callee ∈ aeadRoutines mode := by
    cases mode <;> simp [label, cipherLabel, CallLabel.callee, aeadRoutines]
  have site := front.callReady call rfl label member callee inputs.pc inputs.live inputs.stack
  have entered : AeadReplay mode base call.authority call.cpu (first ++ args ++ callTrace label ready) inside :=
    front.append (.poly (site.start member))
  have reg (r : GPR) (different : r ≠ .rsp) : inside.regs.get r = ready.regs.get r :=
    enteredCall_reg _ _ _ _ different
  have key := (reg .rdi (by decide)).trans inputs.key
  have nonce := (reg .rsi (by decide)).trans inputs.nonce
  have ctr := (reg .rdx (by decide)).trans inputs.counter
  have src := (reg .rcx (by decide)).trans inputs.input
  have dst := (reg .r8 (by decide)).trans inputs.output
  have n : (inside.regs.get .r9).toNat = cipherCount call :=
    (congrArg BitVec.toNat (reg .r9 (by decide))).trans inputs.count
  have keyBytes : readBytes (byteView inside.mem) (aeadKey call.cpu).base 32 = call.key := by
    rw [← call.keyEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadKey call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  have nonceBytes : readBytes (byteView inside.mem) (aeadNonce call.cpu).base 12 = call.nonce := by
    rw [← call.nonceEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadNonce call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  have output := result.reference
  change XorResult inside (runXor inside) at result
  change Crypto.Reference.chacha20Xor (readBytes (byteView inside.mem) (inside.regs.get .rdi) 32)
      (UInt32.ofBitVec ((inside.regs.get .rdx).setWidth 32)) (readBytes (byteView inside.mem) (inside.regs.get .rsi) 12)
      (buffer (byteView inside.mem) (inside.regs.get .rcx) (inside.regs.get .r9).toNat) =
    .ok (buffer (byteView (runXor inside).mem) (inside.regs.get .r8) (inside.regs.get .r9).toNat) at output
  rw [key, nonce, ctr, src, dst, n, keyBytes, nonceBytes, entered.cipher_bytes call] at output
  refine ⟨_, args, body, replay, proof, entry, checked, returned, result.live, stacked,
    registers.preserved (fun i => (saved i).trans (keep i)), output, ?_, ?_, ?_⟩
  · intro p frame away
    have link : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
      change (enteredCall base label ready).regs.get .rsp = _
      rw [enteredCall, Regs.get_set_same, sp, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have floor : inside.regs.get .rsp - 128#64 = (aeadStack call.cpu).base := by rw [link, BitVec.add_sub_cancel]
    have noStack : 128 ≤ (p - (inside.regs.get .rsp - 128#64)).toNat := by rw [floor]; omega
    have noOutput : (inside.regs.get .r9).toNat ≤ (p - inside.regs.get .r8).toNat := by rwa [n, dst]
    have same : (byteView inside.mem).cells p = (byteView s.mem).cells p := by
      rw [show inside.mem = ready.mem.writeSize .q (inside.regs.get .rsp) (resume base label) from rfl,
        memory, byteView_write64]
      apply write64_cells_outside
      rw [link, copy_offset_distance _ _ 128 (by omega)]
      omega
    exact (result.exterior p noStack noOutput).trans (read8_of_cell p same)
  · apply FragmentTrace.of_replay proof pc nextLive
    rw [cipher_args_accesses mode s live]
    cases mode
    · change some [readWord (s.regs.get .r12 + 8#64)] = _
      rw [registers.2.2.1]
      rfl
    · change some [readWord (s.regs.get .rsp + 160#64)] = _
      rw [stack]
      rfl
  · have atXor : inside.rip = Crypto.ChaCha20.atByte (routineAddress base .chaCha20) Crypto.ChaCha20.X86_64.xorOffset := by
      rw [show inside.rip = routineAddress base label.callee from rfl]
      cases mode <;> exact chacha_addresses base
    have head : body = callerObservation label (callPC base label) (aeadWorkspace call.cpu) ++ body.tail := by
      rw (occs := .pos [1]) [observed]
      show callTrace label ready ++ body.tail = _
      rw [callTrace, callerObservation, inputs.pc, sp]
      rfl
    have atStack : inside.regs.get .rsp = aeadWorkspace call.cpu - 8#64 := by
      rw [show inside = enteredCall base label ready from rfl, enteredCall, Regs.get_set_same, sp]
    have countWord : inside.regs.get .r9 = BitVec.ofNat 64 (cipherCount call) := by
      apply BitVec.eq_of_toNat_eq
      rw [n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
    exact ⟨call.authority, inside, runXor inside, checked, head, entry, atXor, atStack, enteredCall_return _ _ _,
      key, nonce, src, dst, countWord, cipher_count_fits call⟩

end Crypto.Poly1305.X86_64
