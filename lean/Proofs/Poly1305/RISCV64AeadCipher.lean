import Proofs.Poly1305.RISCV64AeadInit

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.RISCV64 (enteredFrame enteredFrame_sp enteredFrame_pc setPC)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.RISCV64 (xorBufferState xorBufferState_reg xorCounterAddress xorCountAddress xorWholePath XorEntry StreamEntry NestedEntry StreamGrants WrapperStackGrants
  streamSetup stream_setup_registers wrapperReserve remainingBytes streamKey streamNonce streamCounter
  frameBase counterAddress counterSlot loadedLinked runXor blockSize xorSize xorOffset)

def cipherLabel : AeadMode → CallLabel
  | .seal => .sealCipher
  | .openPacket => .openCipher

def cipherCount {base mode} (call : AeadInvocation base mode) : Nat := mode.ciphertextSize call.text.bytes

def sourceAddr {base mode} (call : AeadInvocation base mode) : Word :=
  (aeadPayload (aeadText call.cpu call.text).base call.text).base

def targetAddr {base mode} (call : AeadInvocation base mode) : Word :=
  (aeadOutput call.cpu call.capacity).base + 24#64

def ciphertextAddress {base mode} (call : AeadInvocation base mode) : Word :=
  match mode with
  | .seal => targetAddr call
  | .openPacket => sourceAddr call

theorem cipher_count_le {base mode} (call : AeadInvocation base mode) :
    cipherCount call ≤ call.text.bytes.size := by
  cases mode
  · exact Nat.le_refl _
  · exact Nat.sub_le ..

theorem AeadInvocation.source_contains {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < cipherCount call) :
    (aeadText call.cpu call.text).Contains (sourceAddr call + BitVec.ofNat 64 i) := by
  unfold sourceAddr aeadPayload
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (call.extent _ (by simp [aeadInputs]))
  change call.text.offset + i < call.text.size
  obtain ⟨_, _, _, room⟩ := call.textLayout
  have := cipher_count_le call
  omega

theorem AeadInvocation.target_contains {base mode} (call : AeadInvocation base mode)
    (capacity : mode.required call.text.bytes ≤ call.capacity) (i : Nat) (hi : i < cipherCount call) :
    (aeadOutput call.cpu call.capacity).Contains (targetAddr call + BitVec.ofNat 64 i) := by
  have offset : 24 ≤ mode.minimumCapacity := by cases mode <;> decide
  change mode.minimumCapacity + cipherCount call ≤ call.capacity at capacity
  unfold targetAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound : 24 + i < call.capacity := by omega
  exact caller_region_contains_offset _ call.outputExtent (24 + i) bound

theorem AeadInvocation.source_read {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < cipherCount call) :
    call.cpu.mem.canRead (atByte (sourceAddr call) i) 1 = true := by
  let r := aeadPayload (aeadText call.cpu call.text).base call.text
  have fit : r.Valid := by
    have whole := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
    obtain ⟨_, _, before, bytes⟩ := call.textLayout
    change (aeadText call.cpu call.text).base.toNat + call.text.size ≤ 2 ^ 64 at whole
    change ((aeadText call.cpu call.text).base + BitVec.ofNat 64 call.text.offset).toNat + call.text.bytes.size ≤ 2 ^ 64
    have positive : 0 < call.text.bytes.size := by have := cipher_count_le call; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : call.text.offset < 2 ^ 64)]
    have bound := Nat.mod_le ((aeadText call.cpu call.text).base.toNat + call.text.offset) (2 ^ 64)
    omega
  exact call.inputRead r (by simp [r, aeadReads, aeadText]) _
    (caller_region_contains_offset r fit i (hi.trans_le (cipher_count_le call)))

structure AeadCipherOperands {base mode} (call : AeadInvocation base mode) (s : CPU) : Prop where
  pc : s.pc = callPC base (cipherLabel mode)
  stack : s.reg 2#5 = aeadWorkspace call.cpu
  key : s.reg 10#5 = (aeadKey call.cpu).base
  nonce : s.reg 11#5 = (aeadNonce call.cpu).base
  counter : s.reg 12#5 = aeadWorkspace call.cpu + 128#64
  counterWord : s.mem.read32 (s.reg 12#5) = 1#32
  input : s.reg 13#5 = sourceAddr call
  output : s.reg 15#5 = targetAddr call
  count : s.reg 14#5 = aeadWorkspace call.cpu + 136#64
  countWord : (s.mem.read64 (s.reg 14#5)).toNat = cipherCount call

private theorem cipher_caller (mode : AeadMode) : (cipherLabel mode).caller = aeadRoutine mode := by
  cases mode <;> rfl

private theorem cipher_callee (mode : AeadMode) : (cipherLabel mode).callee = .chaCha20Xor := by
  cases mode <;> rfl

theorem AeadInvocation.stack_distance {base mode} (call : AeadInvocation base mode)
    (p : Word) (off : Nat) (within : off ≤ 544) (apart : ¬(aeadStack call.cpu).Contains p) :
    544 - off ≤ (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 off)).toNat := by
  have far := caller_outside_delta _ call.stackExtent p apart
  change 544 ≤ _ at far
  rw [copy_offset_distance _ _ off (by omega)]
  omega

attribute [local irreducible] streamSetup runXor

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15500000 in
theorem aead_cipher_call {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s)
    (args : AeadCipherOperands call s) (capacity : mode.required call.text.bytes ≤ call.capacity) :
    let called := enteredCall base (cipherLabel mode) s
    let inside := xorBufferState called
    let out := runXor inside
    ∃ events, AeadReplay mode base call.cpu (first ++ events) out ∧
      Crypto.ChaCha20.RISCV64.LinkedExecution (routineAddress base .chaCha20) called
        (xorWholePath called) events.tail out ∧
      XorEntry inside ∧ Crypto.ChaCha20.RISCV64.XorResult inside out ∧
      out.pc = resume base (cipherLabel mode) ∧ out.reg 2#5 = aeadWorkspace call.cpu ∧
      events = [.fetch (callPC base (cipherLabel mode)) 4] :: events.tail := by
  let label := cipherLabel mode
  let called := enteredCall base label s
  let inside := xorBufferState called
  let setup := streamSetup inside
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have caller : label.caller ∈ aeadRoutines mode := cipher_caller mode ▸ active
  have blk : CallRoutine.chaCha20 ∈ aeadRoutines mode := by simp [aeadRoutines]
  have wrapper : CallRoutine.chaCha20Xor ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := cipher_callee mode ▸ wrapper
  have site := prior.callReady call rfl label caller callee args.pc
  have baseCode := prior.keeps_code (call.codeGrants _ blk) (call.code _ blk)
  have xorCode := prior.keeps_code (call.codeGrants _ wrapper) (call.code _ wrapper)
  have original (r : Reg) (other : r ≠ 1#5) : called.reg r = s.reg r := enteredCall_reg _ _ _ _ other
  have get (r : Reg) (link : r ≠ 1#5) (tmp : r ≠ 5#5) (ctr : r ≠ 12#5) (count : r ≠ 14#5) (dst : r ≠ 15#5) :
      inside.reg r = s.reg r := by
    exact (xorBufferState_reg called r tmp ctr count dst).trans (original r link)
  have rawCounter : xorCounterAddress called = aeadWorkspace call.cpu + 128#64 :=
    (original _ (by decide)).trans args.counter
  have rawCount : xorCountAddress called = aeadWorkspace call.cpu + 136#64 :=
    (original _ (by decide)).trans args.count
  have counterReg : inside.reg 12#5 = 1#64 := by
    have load : called.mem.read32 (xorCounterAddress called) = 1#32 := by
      change s.mem.read32 (called.reg 12#5) = 1#32
      rw [original _ (by decide), args.counterWord]
    simp (config := {decide := true}) [inside, xorBufferState, setPC, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set, load]
  have targetReg : inside.reg 14#5 = targetAddr call := by
    simpa (config := {decide := true}) [inside, xorBufferState, setPC, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using (original _ (by decide)).trans args.output
  have countReg : (inside.reg 15#5).toNat = cipherCount call := by
    have load : (called.mem.read64 (xorCountAddress called)).toNat = cipherCount call := by
      change (s.mem.read64 (called.reg 14#5)).toNat = _
      rw [original _ (by decide), args.countWord]
    simpa (config := {decide := true}) [inside, xorBufferState, setPC, Crypto.RISCV64.CPU.reg,
      Crypto.RISCV64.CPU.put, Vector.getElem_set] using load
  obtain ⟨sp, mem, sk, sn, sc, ss, st, sl⟩ := stream_setup_registers inside
  have ws : inside.reg 2#5 = aeadWorkspace call.cpu := (get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.stack
  have stack : setup.reg 2#5 = (aeadStack call.cpu).base + 96#64 := by
    rw [sp, enteredFrame_sp, ws, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have low : frameBase setup = (aeadStack call.cpu).base := by
    rw [frameBase, stack, BitVec.add_sub_cancel]
  have saved : Crypto.ChaCha20.RISCV64.savedBase inside = (aeadStack call.cpu).base + 160#64 := by
    rw [Crypto.ChaCha20.RISCV64.savedBase, ws, aead_workspace]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have key : streamKey setup = (aeadKey call.cpu).base := sk.trans ((get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.key)
  have nonce : streamNonce setup = (aeadNonce call.cpu).base := sn.trans ((get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.nonce)
  have source : Crypto.ChaCha20.RISCV64.source setup = sourceAddr call := ss.trans ((get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.input)
  have target : Crypto.ChaCha20.RISCV64.target setup = targetAddr call := st.trans targetReg
  have n : (inside.reg 15#5).toNat = cipherCount call := countReg
  have length : remainingBytes setup = cipherCount call := sl.trans n
  have ctr : streamCounter setup = 1 := by rw [sc, counterReg]; rfl
  have calledPC : called.pc = routineAddress base .chaCha20Xor := cipher_callee mode ▸ rfl
  have entryPC : inside.pc = routineAddress base .chaCha20Xor + 10#64 :=
    congrArg (· + 10#64) calledPC
  have setupPC : setup.pc = routineAddress base .chaCha20Xor + 50#64 := by
    change (streamSetup inside).pc = _
    rw [streamSetup, Crypto.ChaCha20.RISCV64.setup_effect]
    change (enteredFrame .entry inside).pc + 12#64 = _
    simp only [enteredFrame_pc, entryPC, BitVec.add_assoc, BitVec.reduceAdd]
  have even : setup.pc.toNat % 2 = 0 := by
    rw [setupPC, BitVec.toNat_add]
    have aligned := xorCode.1.align
    change (routineAddress base .chaCha20Xor).toNat % 2 = 0 at aligned
    change (((routineAddress base .chaCha20Xor).toNat + 50) % 2 ^ 64) % 2 = 0
    omega
  have keyMember : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have nonceMember : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have textMember : aeadText call.cpu call.text ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have apart (r : Region) (member : r ∈ aeadInputs call.cpu call.text call.aad) (p : Word) (here : r.Contains p) :
      ¬(aeadStack call.cpu).Contains p := fun clash => call.stackInputs r member _ ⟨clash, here⟩
  have far (p : Word) (away : ¬(aeadStack call.cpu).Contains p) :
      96 ≤ (p - frameBase setup).toNat ∧ 64 ≤ (p - setup.reg 2#5).toNat ∧
      4 ≤ (p - counterAddress setup).toNat := by
    rw [counterAddress, low, stack, BitVec.add_assoc]
    change 96 ≤ _ ∧ 64 ≤ _ ∧ 4 ≤ (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 264)).toNat
    exact ⟨(by decide : 96 ≤ 544 - 0).trans (by simpa only [BitVec.add_zero] using call.stack_distance p 0 (by decide) away),
      (by decide : 64 ≤ 544 - 96).trans (call.stack_distance p 96 (by decide) away),
      (by decide : 4 ≤ 544 - 264).trans (call.stack_distance p 264 (by decide) away)⟩
  have savedAway (p : Word) (away : ¬(aeadStack call.cpu).Contains p) :
      104 ≤ (p - Crypto.ChaCha20.RISCV64.savedBase inside).toNat := by
    rw [saved]
    exact (by decide : 104 ≤ 544 - 160).trans (call.stack_distance p 160 (by decide) away)
  have keyInside (i : Nat) (hi : i < 32) :=
    caller_region_contains_offset (aeadKey call.cpu) (call.extent _ keyMember) i hi
  have nonceInside (i : Nat) (hi : i < 12) :=
    caller_region_contains_offset (aeadNonce call.cpu) (call.extent _ nonceMember) i hi
  have sep (r : Region) (member : r ∈ aeadInputs call.cpu call.text call.aad) (p : Word) (len : Nat)
      (covers : ∀ i < len, r.Contains (atByte p i)) : ∀ i < len, ∀ j < cipherCount call,
        atByte p i ≠ atByte (targetAddr call) j := by
    intro i hi j hj cl
    exact call.outputInputs r member _ ⟨call.target_contains capacity j hj, by
      change r.Contains (atByte (targetAddr call) j)
      rw [← cl]
      exact covers i hi⟩
  have stream : StreamEntry setup := by
    refine ⟨⟨even, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [key]; exact fun i hi => (far _ (apart _ keyMember _ (keyInside i hi))).2.1
    · rw [nonce]; exact fun i hi => (far _ (apart _ nonceMember _ (nonceInside i hi))).2.1
    · rw [key]; exact fun i hi => (far _ (apart _ keyMember _ (keyInside i hi))).1
    · rw [nonce]; exact fun i hi => (far _ (apart _ nonceMember _ (nonceInside i hi))).1
    · rw [key]; exact fun i hi => (far _ (apart _ keyMember _ (keyInside i hi))).2.2
    · rw [nonce]; exact fun i hi => (far _ (apart _ nonceMember _ (nonceInside i hi))).2.2
    · rw [source, length]; exact fun i hi => far _ (apart _ textMember _ (call.source_contains i hi))
    · rw [target, length]; exact fun i hi => far _ (fun cl => call.stackOutput _ ⟨cl, call.target_contains capacity i hi⟩)
    · rw [source, target, length]; exact sep _ textMember _ _ call.source_contains
    · rw [key, target, length]; exact sep _ keyMember _ _ keyInside
    · rw [nonce, target, length]; exact sep _ nonceMember _ _ nonceInside
  have entry : XorEntry inside := by
    have link : inside.reg 1#5 = resume base label :=
      (xorBufferState_reg called _ (by decide) (by decide) (by decide) (by decide)).trans
        (enteredCall_link base label s)
    refine ⟨link.symm ▸ site.resume_even, stream, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ctr, length]
      exact cipher_chunks_count (cipherCount call) call.counter
    · rw [get _ (by decide) (by decide) (by decide) (by decide) (by decide), args.key]
      exact fun i hi => savedAway _ (apart _ keyMember _ (keyInside i hi))
    · rw [get _ (by decide) (by decide) (by decide) (by decide) (by decide), args.nonce]
      exact fun i hi => savedAway _ (apart _ nonceMember _ (nonceInside i hi))
    · rw [get 13#5 (by decide) (by decide) (by decide) (by decide) (by decide), args.input, n]
      exact fun i hi => savedAway _ (apart _ textMember _ (call.source_contains i hi))
    · rw [length, target]
      intro i hi
      let r : Region := ⟨targetAddr call, cipherCount call⟩
      have valid : r.Valid := by
        have whole := call.outputExtent
        change (aeadOutput call.cpu call.capacity).base.toNat + call.capacity ≤ 2 ^ 64 at whole
        have least : 24 ≤ mode.minimumCapacity := by cases mode <;> decide
        change mode.minimumCapacity + cipherCount call ≤ call.capacity at capacity
        change ((aeadOutput call.cpu call.capacity).base + 24#64).toNat + cipherCount call ≤ 2 ^ 64
        rw [BitVec.toNat_add]
        change (((aeadOutput call.cpu call.capacity).base.toNat + 24) % 2 ^ 64) + cipherCount call ≤ 2 ^ 64
        have bound := Nat.mod_le ((aeadOutput call.cpu call.capacity).base.toNat + 24) (2 ^ 64)
        omega
      have inStack : (aeadStack call.cpu).Contains (atByte (Crypto.ChaCha20.RISCV64.savedBase inside) i) := by
        rw [atByte, saved, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ call.stackExtent (160 + i) (by change 160 + i < 544; omega)
      apply caller_outside_delta r valid
      intro clash
      have delta := Crypto.ARM64.Imported.address_reconstruct (targetAddr call) (atByte (Crypto.ChaCha20.RISCV64.savedBase inside) i)
      change (targetAddr call).toNat ≤ _ ∧ _ < (targetAddr call).toNat + cipherCount call at clash
      have fit : (atByte (Crypto.ChaCha20.RISCV64.savedBase inside) i - targetAddr call).toNat < cipherCount call := by
        rw [BitVec.toNat_sub_of_le clash.1]
        omega
      exact call.stackOutput _ ⟨inStack, delta ▸ call.target_contains capacity _ fit⟩
  have grants source size := prior.memory_grants source size
  have frame : wrapperReserve inside = (aeadStack call.cpu).base + 96#64 := by
    rw [wrapperReserve, ws, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have align16 : (setup.reg 2#5).toNat % 16 = 0 := by
    rw [sp, enteredFrame_sp, ws]
    have h := call.stackAlign
    simp only [aeadWorkspace, reservedStack, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change ((2 ^ 64 - 176 + ((2 ^ 64 - 272 + (call.cpu.reg 2#5).toNat) % 2 ^ 64)) % 2 ^ 64) % 16 = 0
    omega
  have slots : WrapperStackGrants (wrapperReserve inside) s.mem := by
    refine ⟨?_, ?_, ?_⟩
    · rw [frame, ← stack]; omega
    · intro i hi
      rw [atByte, frame, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (grants _ _).2 (call.stack_canRead (96 + (64 + 8 * i)) 8 (by omega))
    · intro i hi
      rw [atByte, frame, BitVec.add_assoc, ← BitVec.ofNat_add, (grants _ _).1]
      exact call.stack_canWrite (96 + (64 + 8 * i)) 8 (by omega)
  have limits : StreamGrants setup s.mem := by
    refine ⟨align16, key.symm ▸ call.keyAlign, nonce.symm ▸ call.nonceAlign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      rw [source]
      exact aligned_add _ _ call.textAlign (by rw [BitVec.toNat_ofNat]; have := call.textLayout.2.1; omega)
    · intro _
      rw [target]
      exact aligned_add (aeadOutput call.cpu call.capacity).base 24#64 call.outputAlign (by decide)
    · rw [key]
      apply (grants _ _).2
      simpa only [BitVec.add_zero] using caller_region_read _ _ (call.extent _ keyMember)
        (call.inputRead _ (by simp [aeadReads])) 0 32 (by change 0 + 32 ≤ 32; decide)
    · rw [nonce]
      apply (grants _ _).2
      simpa only [BitVec.add_zero] using caller_region_read _ _ (call.extent _ nonceMember)
        (call.inputRead _ (by simp [aeadReads])) 0 12 (by change 0 + 12 ≤ 12; decide)
    · rw [low]
      apply (grants _ _).2
      simpa only [BitVec.add_zero] using call.stack_canRead 0 96 (by decide)
    · rw [low, (grants _ _).1]
      simpa only [BitVec.add_zero] using call.stack_canWrite 0 96 (by decide)
    · intro i hi
      rw [atByte, stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (grants _ _).2 (call.stack_canRead (96 + i) 1 (by omega))
    · intro i hi
      rw [atByte, stack, BitVec.add_assoc, ← BitVec.ofNat_add, (grants _ _).1]
      exact call.stack_canWrite (96 + i) 1 (by omega)
    · rw [counterAddress, stack, BitVec.add_assoc]
      exact (grants _ _).2 (call.stack_canRead 264 4 (by decide))
    · rw [counterAddress, stack, BitVec.add_assoc, (grants _ _).1]
      exact call.stack_canWrite 264 4 (by decide)
    · rw [source, length]
      exact fun i hi => (grants _ _).2 (call.source_read i hi)
    · rw [target, length]
      intro i hi
      rw [(grants _ _).1]
      exact call.outputWrite _ (call.target_contains capacity i hi)
  have image : loadedLinked (routineAddress base .chaCha20) called := by
    refine ⟨block_prefix s _ baseCode.2, ?_⟩
    change Crypto.Keccak256.CodeLoaded _ (routineAddress base .chaCha20 + BitVec.ofNat 64 xorOffset) _
    rw [← chacha_addresses]
    exact xorCode.2
  have xorExec : s.mem.canExec (routineAddress base .chaCha20Xor) xorSize = true := by
    have size : Crypto.Keccak256.byteLength (routineInstructions .chaCha20Xor) = xorSize := by decide +kernel
    exact size ▸ xorCode.1.executable
  have rawCounterGrant : (Access.read (xorCounterAddress called) .word).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, rawCounter]
    refine ⟨?_, (grants _ _).2 ?_⟩
    · have h := aligned_add _ 128#64 (aead_workspace_aligned call) (by decide)
      omega
    · rw [aead_workspace, BitVec.add_assoc]
      exact call.stack_canRead 400 4 (by decide)
  have rawCountGrant : (Access.read (xorCountAddress called) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, rawCount]
    refine ⟨aligned_add _ 136#64 (aead_workspace_aligned call) (by decide), (grants _ _).2 ?_⟩
    rw [aead_workspace, BitVec.add_assoc]
    exact call.stack_canRead 408 8 (by decide)
  obtain ⟨events, replay, body, result, returned, stack, observed⟩ := aead_xor_call label s site (cipher_callee mode) caller
    rawCounterGrant rawCountGrant entry slots limits image baseCode.1.align (block_executable s _ baseCode.1) xorExec
  exact ⟨events, prior.append replay, body, entry, result, returned, stack.trans args.stack, observed⟩

end Crypto.Poly1305.RISCV64
