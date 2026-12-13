import Proofs.Poly1305.X86AeadCipher
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset write64_cells_outside write32_cells_outside read32_write32 read32_of_cells read8_of_cell)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event byteView byteView_read byteView_read64 byteView_read32 byteView_write32 byteView_write64 savedReg)
open Crypto.ChaCha20 (readBytes buffer)
open Crypto.ChaCha20.X86_64 (execute runXor XorResult XorEntry xorBufferState xorCounterAddress xorCountAddress xorWholePath)
open Crypto.Reference (sealedCiphertext)

def cipherArgsOffset : AeadMode → Nat
  | .seal => 0x70
  | .openPacket => 0x157

def cipherArgAccesses (sp text : Word) : List DataAccess :=
  [⟨true, sp + 128#64, 4⟩, readWord text, ⟨true, sp + 136#64, 8⟩]

def cipherTraceData {base mode} (call : AeadInvocation base mode) : List DataAccess :=
  cipherArgAccesses (aeadWorkspace call.cpu) (match mode with
    | .seal => (aeadText call.cpu call.text).base + 8#64
    | .openPacket => aeadWorkspace call.cpu + 160#64)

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

private theorem xor_counter_accesses (s : Cpu) :
    localAccesses s aeadXorCounter = some [⟨true, s.regs.get .rsp + 128#64, 4⟩] := by
  simp [aeadXorCounter, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset]

private theorem return_slot_delta (sp off i : Word) :
    sp + off + i - (sp - 8#64) = (off + 8#64) + i := by
  rw [BitVec.sub_eq_add_neg sp, ← BitVec.sub_sub, BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
    BitVec.sub_neg, BitVec.add_assoc, BitVec.add_comm i, ← BitVec.add_assoc]

private theorem cipher_slot_delta (sp i : Word) :
    sp + 128#64 + i - (sp + 136#64) = i - 8#64 := by
  have bytes : (128#64 : Word) + -(136#64) = -(8#64) := by decide
  rw [← BitVec.sub_sub, BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.add_comm 128#64]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, bytes]

private theorem before_slot_delta (p base : Word) (off : Nat)
    (low : (p - base).toNat < off) (small : off ≤ 272) :
    8 ≤ (p - (base + BitVec.ofNat 64 off)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - off + (p - base).toNat < 2 ^ 64)]
  omega

private def cipherArgReadAddress (mode : AeadMode) (s : Cpu) : Word :=
  match mode with
  | .seal => s.regs.get .r12 + 8#64
  | .openPacket => s.regs.get .rsp + 160#64

set_option maxHeartbeats 3500000 in
private theorem cipher_args_accesses (mode : AeadMode) (s : Cpu) (running : s.ms = none) :
    dataEvents (cipherArgs mode) s = some (cipherArgAccesses (s.regs.get .rsp) (cipherArgReadAddress mode s)) := by
  cases mode <;> simp only [cipherArgs, sealCipherArgs, openCipherArgs, dataEvents, lea_word_accesses, load_word_accesses,
    move_accesses, add_reg_accesses, save_word_accesses, xor_counter_accesses, Option.bind_some, Option.map_some, List.nil_append,
    List.append_nil, List.cons_append]
  all_goals
    simp (config := {decide := true}) [cipherArgAccesses, cipherArgReadAddress, move_effect, xor_counter_one, lea_word_effect, load_word_effect, add_reg_effect, Regs.get_set_ne,
      running, writeWord]

private theorem cipher_slot_grant {base mode} (call : AeadInvocation base mode) (sp : Word)
    (stack : sp = aeadWorkspace call.cpu) (off bytes : Nat) (fit : 136 + off + bytes ≤ 352) :
    DataPermitted call.authority ⟨true, sp + BitVec.ofNat 64 off, bytes⟩ := by
  rintro p ⟨i, hi, rfl⟩
  change i < bytes at hi
  change Writable call.authority (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
  rw [stack, aead_workspace, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact call.stack_write (136 + (off + i)) (by omega)

set_option maxHeartbeats 2000000 in
private theorem cipher_args_grants {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (live : s.ms = none) (stack : s.regs.get .rsp = aeadWorkspace call.cpu) (regs : inputRegisters call s) :
    DataGrants call.authority (cipherArgs mode) s := by
  let addr := cipherArgReadAddress mode s
  have source : DataPermitted call.authority (readWord addr) := by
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
  have grants : ∀ a ∈ cipherArgAccesses (s.regs.get .rsp) addr, DataPermitted call.authority a := by
    intro a member
    simp only [cipherArgAccesses, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact cipher_slot_grant call _ stack 128 4 (by decide)
    · exact source
    · exact cipher_slot_grant call _ stack 136 8 (by decide)
  dsimp [addr] at grants
  exact data_grants_of_events (cipher_args_accesses mode s live) grants

set_option maxHeartbeats 4000000 in
private theorem counter_store_keeps_source {base mode} (call : AeadInvocation base mode) (s : Cpu)
    (stack : s.regs.get .rsp = aeadWorkspace call.cpu) (regs : inputRegisters call s) :
    cipherSource mode {s with mem := s.mem.writeSize .d (s.regs.get .rsp + 128#64) 1#64} = cipherSource mode s := by
  have counterAddress : s.regs.get .rsp + 128#64 = (aeadStack call.cpu).base + 264#64 := by
    rw [stack, aead_workspace, BitVec.add_assoc]
    rfl
  have read (address : Word) (outside : ∀ i : Fin 8,
      4 ≤ (address + BitVec.ofNat 64 i.val - (s.regs.get .rsp + 128#64)).toNat) :
      (s.mem.writeSize .d (s.regs.get .rsp + 128#64) 1#64).readSize .q address = s.mem.readSize .q address := by
    rw [byteView_read64, byteView_read64, show (1#64 : Word) = (1#32).setWidth 64 by rfl, byteView_write32]
    exact read64_eq_of_cells _ (fun i => write32_cells_outside _ _ _ _ (outside i))
  cases mode
  · simp only [cipherSource]
    apply congrArg (fun value : Word => value + s.regs.get .r12)
    apply read
    intro i
    rw [counterAddress, regs.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have member : aeadText call.cpu call.text ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have h := caller_region_contains_offset _ (call.extent _ member) (8 + i.val) (by
      have header := call.textLayout.1
      have full := call.textLayout.2.2.1
      have fit := i.isLt
      change 8 + i.val < call.text.size
      omega)
    have away : ¬(aeadStack call.cpu).Contains _ := fun a => call.stackInputs _ member _ ⟨a, h⟩
    exact (by decide : 4 ≤ 352 - 264).trans (call.stack_distance _ 264 (by decide) away)
  · simp only [cipherSource]
    apply read
    intro i
    have fit := i.isLt
    rw [BitVec.add_assoc, show 160#64 + BitVec.ofNat 64 i.val = 128#64 + BitVec.ofNat 64 (32 + i.val) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, ← BitVec.add_assoc, BitVec.add_comm (s.regs.get .rsp + 128#64), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 + i.val < 2 ^ 64)]
    omega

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
      XorEntry (xorBufferState (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))) ∧
      Crypto.ChaCha20.X86_64.LinkedReplay (routineAddress base .chaCha20) call.authority
        (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))
        (xorWholePath (enteredCall base (cipherLabel mode) (execute (cipherArgs mode) s))) body.tail out ∧
      out.rip = resume base (cipherLabel mode) ∧ out.ms = none ∧ out.regs.get .rsp = aeadWorkspace call.cpu ∧
      inputRegisters call out ∧
      Crypto.Reference.chacha20Xor call.key 1 call.nonce (inputBytes mode call.text.bytes) =
        .ok (buffer (byteView out.mem) (targetAddr call) (cipherCount call)) ∧
      (∀ p, 136 ≤ (p - (aeadStack call.cpu).base).toNat →
        ((p - (aeadStack call.cpu).base).toNat < 264 ∨ 280 ≤ (p - (aeadStack call.cpu).base).toNat) → cipherCount call ≤ (p - targetAddr call).toNat →
        out.mem.read p = s.mem.read p) ∧
      FragmentTrace (cipherArgs mode) (routineAddress base (aeadRoutine mode) +
        BitVec.ofNat 64 (cipherArgsOffset mode)) (cipherTraceData call) args ∧
      CipherCallTrace base (cipherLabel mode) (aeadWorkspace call.cpu) (aeadKey call.cpu).base
        (aeadNonce call.cpu).base (sourceAddr call) (targetAddr call) (cipherCount call) body := by
  let ready := execute (cipherArgs mode) s
  let label := cipherLabel mode
  let called := enteredCall base label ready
  let inside := xorBufferState called
  obtain ⟨whereTo, nextLive, memory, regs⟩ := cipher_args_effect mode s live (counter_store_keeps_source call s stack registers)
  change ready.rip = _ at whereTo
  change ready.mem = cipherArgMemory s at memory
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
    · rw [regs]; simp [Regs.get_set_ne, stack]
    · rw [regs]; simp [Regs.get_set_ne, stack]
    · rw [regs]; simpa [Regs.get_set_ne] using source
    · rw [regs]; simp [Regs.get_set_ne, registers.2.2.2.2.1, targetAddr]
  have calledSP : called.regs.get .rsp = s.regs.get .rsp - 8#64 := by
    rw [show called = enteredCall base label ready from rfl, enteredCall, Regs.get_set_same, sp, stack]
  have returnDisjoint (i : Nat) (small : i < 8) :
      8 ≤ (s.regs.get .rsp + 128#64 + BitVec.ofNat 64 i - called.regs.get .rsp).toNat ∧
      8 ≤ (s.regs.get .rsp + 136#64 + BitVec.ofNat 64 i - called.regs.get .rsp).toNat := by
    rw [calledSP]
    have fits : BitVec.toNat (BitVec.ofNat 64 i) = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    rw [return_slot_delta, return_slot_delta]
    change 8 ≤ (136#64 + BitVec.ofNat 64 i).toNat ∧ 8 ≤ (144#64 + BitVec.ofNat 64 i).toNat
    rw [BitVec.toNat_add, BitVec.toNat_add, fits]
    have values : (136#64 : Word).toNat = 136 ∧ (144#64 : Word).toNat = 144 := by decide
    rw [values.1, values.2]
    omega
  have savedWords :
      (byteView called.mem).cells = ((byteView ready.mem).write64 (called.regs.get .rsp) (resume base label)).cells := by
    change (byteView (ready.mem.writeSize .q (called.regs.get .rsp) (resume base label))).cells = _
    rw [byteView_write64]
  have preMarshal : byteView ready.mem =
      ((byteView s.mem).write32 (s.regs.get .rsp + 128#64) 1#32).write64
        (s.regs.get .rsp + 136#64) (s.regs.get .r15) := by
    rw [memory, cipherArgMemory, byteView_write64,
      show (1#64 : Word) = (1#32).setWidth 64 by rfl, byteView_write32]
  have savedCounter : (called.mem.readSize .d (ready.regs.get .rdx)).setWidth 32 = 1#32 := by
    rw [inputs.counter, ← stack, byteView_read32]
    trans ((byteView s.mem).write32 (s.regs.get .rsp + 128#64) 1#32).read32 (s.regs.get .rsp + 128#64)
    · apply read32_of_cells
      intro j
      rw [savedWords, preMarshal, write64_cells_outside, write64_cells_outside]
      · rw [cipher_slot_delta, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have fit := j.isLt
        rw [Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
        change 8 ≤ (2 ^ 64 - 8 + j.val) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · exact (returnDisjoint j.val (by have := j.isLt; omega)).1
    · apply read32_write32
  have savedCount : (called.mem.readSize .q (ready.regs.get .r8)).toNat = cipherCount call := by
    rw [inputs.countPtr, ← stack, byteView_read64]
    have h : (byteView called.mem).read64 (s.regs.get .rsp + 136#64) =
        (byteView ready.mem).read64 (s.regs.get .rsp + 136#64) := by
      apply read64_eq_of_cells
      intro j
      rw [savedWords, write64_cells_outside]
      exact (returnDisjoint j.val j.isLt).2
    rw [h, preMarshal]
    have value := writeWords_word ((byteView s.mem).write32 (s.regs.get .rsp + 128#64) 1#32)
      (s.regs.get .rsp + 136#64) (fun _ => s.regs.get .r15) 1 0 (by decide) (by decide)
    have stored := congrArg BitVec.toNat value
    simp only [writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at stored
    exact stored.trans count
  obtain ⟨body, replay, checked, entry, result, returned, stacked, saved, observed⟩ :=
    aead_cipher_call call front inputs savedCounter savedCount capacity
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
  have entered : AeadReplay mode base call.authority call.cpu (first ++ args ++ callTrace label ready) called :=
    front.append (.poly (site.start member))
  have raw (r : GPR) (different : r ≠ .rsp) : called.regs.get r = ready.regs.get r :=
    enteredCall_reg _ _ _ _ different
  have reg (r : GPR) (different : r ≠ .rsp) (a : .rdx ≠ r) (b : .r10 ≠ r) (c : .r8 ≠ r) (d : .r9 ≠ r) :
      inside.regs.get r = ready.regs.get r := by
    simp only [inside, xorBufferState]
    rw [Regs.get_set_ne _ _ _ _ d, Regs.get_set_ne _ _ _ _ c,
      Regs.get_set_ne _ _ _ _ b, Regs.get_set_ne _ _ _ _ a]
    exact raw r different
  have key := (reg .rdi (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs.key
  have nonce := (reg .rsi (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs.nonce
  have ctr : (inside.regs.get .rdx).setWidth 32 = 1#32 := by
    simp (config := {decide := true}) only [inside, xorBufferState, Regs.get_set_ne, Regs.get_set_same,
      xorCounterAddress, raw .rdx (by decide), BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact savedCounter
  have src := (reg .rcx (by decide) (by decide) (by decide) (by decide) (by decide)).trans inputs.input
  have dst : inside.regs.get .r8 = targetAddr call := by
    simp (config := {decide := true}) only [inside, xorBufferState, Regs.get_set_ne, Regs.get_set_same]
    exact (raw .r9 (by decide)).trans inputs.output
  have n : (inside.regs.get .r9).toNat = cipherCount call := by
    simp only [inside, xorBufferState, Regs.get_set_same, xorCountAddress, raw .r8 (by decide)]
    exact savedCount
  have keyBytes : readBytes (byteView inside.mem) (aeadKey call.cpu).base 32 = call.key := by
    rw [← call.keyEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadKey call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    change (readBytes (byteView called.mem) _ _)[i] = _
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  have nonceBytes : readBytes (byteView inside.mem) (aeadNonce call.cpu).base 12 = call.nonce := by
    rw [← call.nonceEncoding]
    apply Vector.ext
    intro i hi
    have member : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
    have region := caller_region_contains_offset _ (call.extent _ member) i (show i < (aeadNonce call.cpu).bytes from hi)
    have same := entered.input_cells call _ member _ region
    change (readBytes (byteView called.mem) _ _)[i] = _
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, same]
  have output := result.reference
  change XorResult inside (runXor inside) at result
  change Crypto.Reference.chacha20Xor (readBytes (byteView inside.mem) (inside.regs.get .rdi) 32)
      (UInt32.ofBitVec ((inside.regs.get .rdx).setWidth 32)) (readBytes (byteView inside.mem) (inside.regs.get .rsi) 12)
      (buffer (byteView inside.mem) (inside.regs.get .rcx) (inside.regs.get .r9).toNat) =
    .ok (buffer (byteView (runXor inside).mem) (inside.regs.get .r8) (inside.regs.get .r9).toNat) at output
  rw [key, nonce, ctr, src, dst, n, keyBytes, nonceBytes, show inside.mem = called.mem from rfl, entered.cipher_bytes call] at output
  refine ⟨_, args, body, replay, proof, entry, checked, returned, result.live, stacked,
    registers.preserved (fun i => (saved i).trans (keep i)), output, ?_, ?_, ?_⟩
  · intro p frame scratch away
    have link : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
      change called.regs.get .rsp = _
      change (enteredCall base label ready).regs.get .rsp = _
      rw [enteredCall, Regs.get_set_same, sp, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have floor : inside.regs.get .rsp - 128#64 = (aeadStack call.cpu).base := by rw [link, BitVec.add_sub_cancel]
    have noStack : 128 ≤ (p - (inside.regs.get .rsp - 128#64)).toNat := by rw [floor]; omega
    have noOutput : (inside.regs.get .r9).toNat ≤ (p - inside.regs.get .r8).toNat := by rwa [n, dst]
    have off (i : Nat) (small : i = 264 ∨ i = 272) :
        (if i = 264 then 4 else 8) ≤ (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 i)).toNat := by
      rcases small with rfl | rfl <;> rcases scratch with low | high
      · exact (by decide : 4 ≤ 8).trans (before_slot_delta _ _ 264 low (by decide))
      · have h := copy_offset_distance p (aeadStack call.cpu).base 264 (by omega)
        change 4 ≤ _
        rw [h]
        omega
      · exact before_slot_delta _ _ 272 (by omega) (by decide)
      · have h := copy_offset_distance p (aeadStack call.cpu).base 272 (by omega)
        change 8 ≤ _
        rw [h]
        omega
    have same : (byteView inside.mem).cells p = (byteView s.mem).cells p := by
      rw [show inside.mem = ready.mem.writeSize .q (called.regs.get .rsp) (resume base label) from rfl,
        memory, cipherArgMemory, byteView_write64, byteView_write64,
        show (1#64 : Word) = (1#32).setWidth 64 by rfl, byteView_write32]
      rw [stack, aead_workspace, BitVec.add_assoc, BitVec.add_assoc, show called.regs.get .rsp = _ from link,
        write64_cells_outside, write64_cells_outside, write32_cells_outside]
      · exact off 264 (.inl rfl)
      · exact off 272 (.inr rfl)
      · have h := copy_offset_distance p (aeadStack call.cpu).base 128 (by omega); rw [h]; omega
    exact (result.exterior p noStack noOutput).trans (read8_of_cell p same)
  · apply FragmentTrace.of_replay proof pc nextLive
    rw [cipher_args_accesses mode s live]
    cases mode
    · change some (cipherArgAccesses (s.regs.get .rsp) (s.regs.get .r12 + 8#64)) = _
      rw [stack, registers.2.2.1]
      rfl
    · change some (cipherArgAccesses (s.regs.get .rsp) (s.regs.get .rsp + 160#64)) = _
      rw [stack]
      rfl
  · have atXor : called.rip = Crypto.ChaCha20.atByte (routineAddress base .chaCha20) Crypto.ChaCha20.X86_64.xorOffset := by
      rw [show called.rip = routineAddress base label.callee from rfl]
      cases mode <;> exact chacha_addresses base
    have head : body = callerObservation label (callPC base label) (aeadWorkspace call.cpu) ++ body.tail := by
      rw (occs := .pos [1]) [observed]
      show callTrace label ready ++ body.tail = _
      rw [callTrace, callerObservation, inputs.pc, sp]
      rfl
    have atStack : called.regs.get .rsp = aeadWorkspace call.cpu - 8#64 := by
      rw [show called = enteredCall base label ready from rfl, enteredCall, Regs.get_set_same, sp]
    have countWord : inside.regs.get .r9 = BitVec.ofNat 64 (cipherCount call) := by
      apply BitVec.eq_of_toNat_eq
      rw [n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cipher_count_fits call)]
    exact ⟨call.authority, called, runXor inside, checked, head, entry, atXor, atStack, enteredCall_return _ _ _,
      key, nonce, src, dst, countWord, cipher_count_fits call,
      (raw .rdx (by decide)).trans inputs.counter, (raw .r8 (by decide)).trans inputs.countPtr⟩

end Crypto.Poly1305.X86_64
