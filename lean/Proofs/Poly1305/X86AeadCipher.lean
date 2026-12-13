import Proofs.Poly1305.X86AeadInit
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta bv_add_sub_add_left)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_live frame_saved_outside savedBase)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.ChaCha20.X86_64 (XorEntry StreamEntry StreamCode XorReplayResources StreamAuthority RegionGrants
  LinkedImage linkedImageByte blockSize xorSize xorOffset stream_setup_pc stream_setup_registers
  execute streamSetup streamLength streamKey streamNonce streamCounter sourceBase targetBase literals guardState
  constantAddress callTarget callStack counterStack immutable outsideScratch runXor readMem128_reference)

def cipherLabel : AeadMode → CallLabel
  | .seal => .sealCipher
  | .openPacket => .openCipher

def cipherCount {base mode} (call : AeadInvocation base mode) : Nat := mode.ciphertextSize call.text.bytes

def sourceAddr {base mode} (call : AeadInvocation base mode) : Word :=
  (aeadPayload (aeadText call.cpu call.text).base call.text).base

def targetAddr {base mode} (call : AeadInvocation base mode) : Word :=
  (aeadOutput call.cpu call.capacity).base + 24#64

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
  exact caller_region_contains_offset _ call.outputExtent (24 + i) (by change 24+i < call.capacity; omega)

theorem AeadInvocation.source_read {base mode} (call : AeadInvocation base mode) :
    RegionGrants call.authority false (sourceAddr call) (cipherCount call) := by
  intro i hi
  let r := aeadPayload (aeadText call.cpu call.text).base call.text
  have fit : r.Valid := by
    have whole := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
    have layout := call.textLayout
    obtain ⟨_, _, before, bytes⟩ := layout
    change (aeadText call.cpu call.text).base.toNat + call.text.size ≤ 2 ^ 64 at whole
    change ((aeadText call.cpu call.text).base + BitVec.ofNat 64 call.text.offset).toNat + call.text.bytes.size ≤ 2 ^ 64
    have positive : 0 < call.text.bytes.size := by have := cipher_count_le call; omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : call.text.offset < 2 ^ 64)]
    have wraps := Nat.mod_le ((aeadText call.cpu call.text).base.toNat + call.text.offset) (2 ^ 64)
    omega
  exact call.inputRead r (by simp [r, aeadReads, aeadText]) _
    (caller_region_contains_offset r fit i (hi.trans_le (cipher_count_le call)))

structure AeadCipherOperands {base mode} (call : AeadInvocation base mode) (s : Cpu) : Prop where
  pc : s.rip = callPC base (cipherLabel mode)
  live : s.ms = none
  stack : s.regs.get .rsp = aeadWorkspace call.cpu
  key : s.regs.get .rdi = (aeadKey call.cpu).base
  nonce : s.regs.get .rsi = (aeadNonce call.cpu).base
  counter : s.regs.get .rdx = aeadWorkspace call.cpu + 128#64
  countPtr : s.regs.get .r8 = aeadWorkspace call.cpu + 136#64
  input : s.regs.get .rcx = sourceAddr call
  output : s.regs.get .r9 = targetAddr call

private theorem cipher_caller (mode : AeadMode) : (cipherLabel mode).caller = aeadRoutine mode := by
  cases mode <;> rfl

private theorem cipher_callee (mode : AeadMode) : (cipherLabel mode).callee = .chaCha20Xor := by
  cases mode <;> rfl

open Crypto.ChaCha20.X86_64 (xorBufferState xorCounterAddress xorCountAddress xorOffset)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem cipher_fetch {base mode} (call : AeadInvocation base mode) :
    ∀ p, linkedImageByte (routineAddress base .chaCha20) p → canonical p = true ∧ call.authority.executable p := by
  intro p h
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have size : byteLength (routineInstructions .chaCha20) = blockSize := by decide +kernel
    exact (call.codeGrants .chaCha20 (by simp [aeadRoutines])).code i (size ▸ hi)
  · simp only [atByte, ← chacha_addresses]
    have size : byteLength (routineInstructions .chaCha20Xor) = xorSize := by decide +kernel
    exact (call.codeGrants .chaCha20Xor (by simp [aeadRoutines])).code i (size ▸ hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem stream_code {base mode} (call : AeadInvocation base mode) {p : Word}
    (pc : p = routineAddress base .chaCha20Xor + 43#64) : StreamCode p := by
  have blk (i : Nat) (hi : i < blockSize) :=
    (cipher_fetch call (atByte (routineAddress base .chaCha20) i) (.inl ⟨i, hi, rfl⟩)).1
  have wrapper (i : Nat) (hi : i < xorSize) :=
    (cipher_fetch call (atByte (routineAddress base .chaCha20Xor) i)
      (.inr ⟨i, hi, by rw [chacha_addresses]; rfl⟩)).1
  constructor
  · rw [pc, chacha_addresses, BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have h := blk 0 (by decide)
    have offset : BitVec.ofNat 64 xorOffset + 43#64 + -427#64 = 0#64 := by decide
    rw [offset]
    exact h
  · rw [pc, chacha_addresses, BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact blk 53 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact wrapper 72 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact wrapper 120 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact wrapper 83 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact wrapper 122 (by decide)
  · rw [pc, BitVec.add_assoc]
    exact wrapper 143 (by decide)
  · rw [pc]
    exact wrapper 43 (by decide)

theorem AeadInvocation.stack_distance {base mode} (call : AeadInvocation base mode)
    (p : Word) (off : Nat) (within : off ≤ 352) (apart : ¬(aeadStack call.cpu).Contains p) :
    352 - off ≤ (p - ((aeadStack call.cpu).base + BitVec.ofNat 64 off)).toNat := by
  have far := caller_outside_delta _ call.stackExtent p apart
  change 352 ≤ _ at far
  rw [copy_offset_distance _ _ off (by omega)]
  omega

attribute [local irreducible] streamSetup runXor execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 19000000 in
theorem aead_cipher_call {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (args : AeadCipherOperands call s)
    (counter : ((enteredCall base (cipherLabel mode) s).mem.readSize .d (s.regs.get .rdx)).setWidth 32 = 1#32)
    (size : ((enteredCall base (cipherLabel mode) s).mem.readSize .q (s.regs.get .r8)).toNat = cipherCount call)
    (capacity : mode.required call.text.bytes ≤ call.capacity) :
    let called := enteredCall base (cipherLabel mode) s
    let inside := xorBufferState called
    let out := runXor inside
    ∃ events, AeadReplay mode base call.authority call.cpu (first ++ events) out ∧
      Crypto.ChaCha20.X86_64.LinkedReplay (routineAddress base .chaCha20) call.authority called
        (Crypto.ChaCha20.X86_64.xorWholePath called) events.tail out ∧
      XorEntry inside ∧ Crypto.ChaCha20.X86_64.XorResult inside out ∧ out.rip = resume base (cipherLabel mode) ∧
      out.regs.get .rsp = aeadWorkspace call.cpu ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      events = callTrace (cipherLabel mode) s ++ events.tail := by
  let label := cipherLabel mode
  let called := enteredCall base label s
  let inside := xorBufferState called
  let setup := streamSetup inside
  have active : aeadRoutine mode ∈ aeadRoutines mode := by simp [aeadRoutines]
  have caller : label.caller ∈ aeadRoutines mode := cipher_caller mode ▸ active
  have block : CallRoutine.chaCha20 ∈ aeadRoutines mode := by simp [aeadRoutines]
  have xor : CallRoutine.chaCha20Xor ∈ aeadRoutines mode := by simp [aeadRoutines]
  have callee : label.callee ∈ aeadRoutines mode := cipher_callee mode ▸ xor
  have site := prior.callReady call rfl label caller callee args.pc args.live args.stack
  have exec : AeadReplay mode base call.authority call.cpu (first ++ callTrace label s) called :=
    prior.append (.poly (site.start caller))
  have alive : inside.ms = none := args.live
  have sp : inside.regs.get .rsp = (aeadStack call.cpu).base + 128#64 := by
    change (enteredCall base label s).regs.get .rsp = _
    rw [enteredCall, Regs.get_set_same, args.stack, aead_workspace, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have saved : savedBase inside = (aeadStack call.cpu).base + 80#64 := by
    rw [savedBase, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨ssp, smem, sk, sn, sc, ss, st, sl⟩ := stream_setup_registers inside alive
  have floor : setup.regs.get .rsp = (aeadStack call.cpu).base + 8#64 := by
    rw [ssp, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have linkAddr : callStack setup = (aeadStack call.cpu).base := by
    rw [callStack, floor, BitVec.add_sub_cancel]
  have actualEntry : called.rip = routineAddress base .chaCha20Xor := cipher_callee mode ▸ rfl
  have entryPC : inside.rip = routineAddress base .chaCha20Xor + 11#64 :=
    congrArg (· + 11#64) actualEntry
  have pc : setup.rip = routineAddress base .chaCha20Xor + 43#64 := by
    rw [stream_setup_pc inside alive, entryPC, BitVec.add_assoc]
    rfl
  have raw (r : GPR) (other : r ≠ .rsp) : called.regs.get r = s.regs.get r := enteredCall_reg _ _ _ _ other
  have get (r : GPR) (a : r ≠ .rsp) (b : .rdx ≠ r) (c : .r10 ≠ r) (d : .r8 ≠ r) (e : .r9 ≠ r) :
      inside.regs.get r = s.regs.get r := by
    simp only [inside, xorBufferState]
    rw [Regs.get_set_ne _ _ _ _ e, Regs.get_set_ne _ _ _ _ d,
      Regs.get_set_ne _ _ _ _ c, Regs.get_set_ne _ _ _ _ b]
    exact raw r a
  have keyArg : inside.regs.get .rdi = (aeadKey call.cpu).base := (get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.key
  have nonceArg : inside.regs.get .rsi = (aeadNonce call.cpu).base := (get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.nonce
  have sourceArg : inside.regs.get .rcx = sourceAddr call := (get _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans args.input
  have targetArg : inside.regs.get .r8 = targetAddr call := by
    simp (config := {decide := true}) only [inside, xorBufferState, Regs.get_set_ne, Regs.get_set_same]
    exact (raw .r9 (by decide)).trans args.output
  have key := sk.trans keyArg
  have nonce := sn.trans nonceArg
  have source := ss.trans sourceArg
  have target := st.trans targetArg
  have n : (inside.regs.get .r9).toNat = cipherCount call := by
    simp only [inside, xorBufferState, Regs.get_set_same, xorCountAddress, raw .r8 (by decide)]
    exact size
  have length : streamLength setup = cipherCount call := sl.trans n
  have ctr : streamCounter setup = 1 := by
    rw [sc]
    simp (config := {decide := true}) only [inside, xorBufferState, Regs.get_set_ne, Regs.get_set_same,
      xorCounterAddress, raw .rdx (by decide), BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [counter]
    rfl
  have literal : literals setup = (aeadCipherLiteral base).base := by
    unfold literals guardState constantAddress callTarget Cpu.setRip aeadCipherLiteral
      Crypto.ChaCha20.X86_64.blockLiteralRegion
    rw [pc, chacha_addresses, BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    rfl
  have keyMember : aeadKey call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have nonceMember : aeadNonce call.cpu ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have textMember : aeadText call.cpu call.text ∈ aeadInputs call.cpu call.text call.aad := by simp [aeadInputs]
  have apart (r : Region) (member : r ∈ aeadInputs call.cpu call.text call.aad) (p : Word) (here : r.Contains p) :
      ¬(aeadStack call.cpu).Contains p := fun clash => call.stackInputs r member _ ⟨clash, here⟩
  have stored (p : Word) (outside : ¬(aeadStack call.cpu).Contains p) :
      48 ≤ (p - savedBase inside).toNat := by
    rw [saved]
    exact (by decide : 48 ≤ 352 - 80).trans (call.stack_distance p 80 (by decide) outside)
  have noScratch (p : Word) (outside : ¬(aeadStack call.cpu).Contains p) : outsideScratch setup p := by
    rw [outsideScratch, floor, linkAddr]
    exact ⟨(by decide : 68 ≤ 352 - 8).trans (call.stack_distance p 8 (by decide) outside),
      (by decide : 8 ≤ 352 - 0).trans (by simpa only [BitVec.add_zero] using call.stack_distance p 0 (by decide) outside)⟩
  have literalStack (p : Word) (h : (aeadCipherLiteral base).Contains p) : ¬(aeadStack call.cpu).Contains p :=
    fun clash => call.literalReadonly p h (call.stackWrite p clash).2
  have literalCell (i : Nat) (hi : i < 16) :
      (byteView setup.mem).cells (atByte (aeadCipherLiteral base).base i) =
        (byteView inside.mem).cells (atByte (aeadCipherLiteral base).base i) := by
    have cell := caller_region_contains_offset _ call.literalExtent i hi
    have body := frame_saved_outside .entry inside _ (stored _ (literalStack _ cell))
    rw [smem]
    exact congrArg (fun x => some (none, x)) body
  have literalMemory : setup.readMem128 (literals setup) = Crypto.ChaCha20.X86_64.constantVector := by
    let p := (aeadCipherLiteral base).base
    have low : (byteView setup.mem).read64 p = (byteView inside.mem).read64 p := by
      apply read64_eq_of_cells
      intro j
      exact literalCell j.val (by have := j.isLt; omega)
    have high : (byteView setup.mem).read64 (p + 8#64) = (byteView inside.mem).read64 (p + 8#64) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact literalCell (8 + j.val) (by have := j.isLt; omega)
    have same : setup.readMem128 p = called.readMem128 p := by
      rw [readMem128_reference, readMem128_reference]
      exact congrArg₂ Crypto.ChaCha20.X86_64.lanePair high low
    exact (congrArg (fun a => setup.readMem128 a) literal).trans
      (same.trans (AeadReplay.keep_literal call exec))
  have immutableInput (r : Region) (member : r ∈ aeadInputs call.cpu call.text call.aad) (p : Word) (len : Nat)
      (covers : ∀ i < len, r.Contains (atByte p i)) : immutable setup p len := by
    refine ⟨fun i hi => noScratch _ (apart r member _ (covers i hi)), ?_⟩
    intro i hi j hj collide
    rw [length] at hj
    have output := call.target_contains capacity j hj
    rw [target] at collide
    exact call.outputInputs r member _ ⟨output, by
      change r.Contains (atByte (targetAddr call) j)
      rw [← collide]
      exact covers i hi⟩
  have stream : StreamEntry setup := by
    refine ⟨stream_code call pc, ?_, literalMemory, ?_, ?_, ?_, ?_, ?_⟩
    · have liveFrame : (enteredFrame .entry inside).ms = none := (entered_frame_live _ _).trans alive
      have ready := Crypto.ChaCha20.X86_64.stream_setup_effect (enteredFrame .entry inside) liveFrame
      have running : setup.ms = none := by
        rw [show setup = execute Crypto.ChaCha20.X86_64.inputSetup (enteredFrame .entry inside) by
          unfold setup streamSetup
          rfl, ready]
        exact liveFrame
      exact X86.stopped_of_live running
    · rw [key]
      exact immutableInput _ keyMember _ _ (fun i hi => caller_region_contains_offset _ (call.extent _ keyMember) i hi)
    · rw [nonce]
      exact immutableInput _ nonceMember _ _ (fun i hi => caller_region_contains_offset _ (call.extent _ nonceMember) i hi)
    · rw [literal]
      refine ⟨fun i hi => noScratch _ (literalStack _ (caller_region_contains_offset _ call.literalExtent i hi)), ?_⟩
      intro i hi j hj collide
      rw [length] at hj
      rw [target] at collide
      exact call.literalReadonly _ (caller_region_contains_offset _ call.literalExtent i hi)
        (call.outputWrite _ (by
          change (aeadOutput call.cpu call.capacity).Contains (atByte (aeadCipherLiteral base).base i)
          rw [collide]
          exact call.target_contains capacity j hj)).2
    · rw [source, length]
      exact immutableInput _ textMember _ _ call.source_contains
    · rw [length, target]
      intro i hi
      exact noScratch _ (fun clash => call.stackOutput _ ⟨clash, call.target_contains capacity i hi⟩)
  have entry : XorEntry inside := by
    refine ⟨alive, ?_, stream, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show inside.mem = called.mem from rfl, show inside.regs.get .rsp = called.regs.get .rsp by simp (config := {decide := true}) [inside, xorBufferState, Regs.get_set_ne], enteredCall_return]
      exact site.canonicalResume
    · rw [ctr, length]
      exact cipher_chunks_count (cipherCount call) call.counter
    · rw [keyArg]
      exact fun i hi => stored _ (apart _ keyMember _
        (caller_region_contains_offset _ (call.extent _ keyMember) i hi))
    · rw [nonceArg]
      exact fun i hi => stored _ (apart _ nonceMember _
        (caller_region_contains_offset _ (call.extent _ nonceMember) i hi))
    · rw [sourceArg, n]
      exact fun i hi => stored _ (apart _ textMember _ (call.source_contains i hi))
    · rw [length, target]
      intro i hi
      let r : Region := ⟨targetAddr call, cipherCount call⟩
      have targetValid : r.Valid := by
        have whole := call.outputExtent
        change (aeadOutput call.cpu call.capacity).base.toNat + call.capacity ≤ 2 ^ 64 at whole
        have least : 24 ≤ mode.minimumCapacity := by cases mode <;> decide
        change mode.minimumCapacity + cipherCount call ≤ call.capacity at capacity
        change ((aeadOutput call.cpu call.capacity).base + 24#64).toNat + cipherCount call ≤ 2 ^ 64
        rw [BitVec.toNat_add]
        change (((aeadOutput call.cpu call.capacity).base.toNat + 24) % 2 ^ 64) + cipherCount call ≤ 2 ^ 64
        have bound := Nat.mod_le ((aeadOutput call.cpu call.capacity).base.toNat + 24) (2 ^ 64)
        omega
      have inStack : (aeadStack call.cpu).Contains (atByte (savedBase inside) i) := by
        rw [atByte, saved, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ call.stackExtent (80 + i) (by change 80 + i < 352; omega)
      apply caller_outside_delta r targetValid
      intro clash
      have inOutput : (aeadOutput call.cpu call.capacity).Contains (atByte (savedBase inside) i) := by
        have delta := Crypto.ARM64.Imported.address_reconstruct (targetAddr call) (atByte (savedBase inside) i)
        change (targetAddr call).toNat ≤ _ ∧ _ < (targetAddr call).toNat + cipherCount call at clash
        have fit : (atByte (savedBase inside) i - targetAddr call).toNat < cipherCount call := by
          rw [BitVec.toNat_sub_of_le clash.1]
          omega
        rw [← delta]
        exact call.target_contains capacity _ fit
      exact call.stackOutput _ ⟨inStack, inOutput⟩
  have readStack (off len : Nat) (within : off + len ≤ 352) :
      RegionGrants call.authority false ((aeadStack call.cpu).base + BitVec.ofNat 64 off) len := by
    intro i hi
    rw [atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_read (off + i) (by omega)
  have writeStack (off len : Nat) (within : off + len ≤ 352) :
      RegionGrants call.authority true ((aeadStack call.cpu).base + BitVec.ofNat 64 off) len := by
    intro i hi
    rw [atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.stack_write (off + i) (by omega)
  have streamGrants : StreamAuthority (routineAddress base .chaCha20) setup call.authority := by
    refine ⟨fun i hi => cipher_fetch call _ (.inl ⟨i, hi, rfl⟩), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact call.literalRead _ (caller_region_contains_offset _ call.literalExtent i hi)
    · rw [key]
      exact fun i hi => call.inputRead _ (by simp [aeadReads]) _
        (caller_region_contains_offset _ (call.extent _ keyMember) i hi)
    · rw [nonce]
      exact fun i hi => call.inputRead _ (by simp [aeadReads]) _
        (caller_region_contains_offset _ (call.extent _ nonceMember) i hi)
    · rw [source, length]
      exact call.source_read
    · rw [target, length]
      exact fun i hi => call.outputWrite _ (call.target_contains capacity i hi)
    · rw [floor]
      exact writeStack 8 64 (by decide)
    · rw [floor]
      exact readStack 8 64 (by decide)
    · rw [counterStack, floor, BitVec.add_assoc]
      exact writeStack 72 4 (by decide)
    · rw [counterStack, floor, BitVec.add_assoc]
      exact readStack 72 4 (by decide)
    · rw [linkAddr]
      simpa only [BitVec.add_zero] using writeStack 0 8 (by decide)
    · rw [linkAddr]
      simpa only [BitVec.add_zero] using readStack 0 8 (by decide)
  have resources : XorReplayResources (routineAddress base .chaCha20) inside call.authority := by
    refine ⟨?_, entry, ?_, ?_, ?_, streamGrants⟩
    · rw [entryPC, chacha_addresses base]
      exact Crypto.ChaCha20.atByte_add _ xorOffset 11
    · rw [sp, BitVec.add_sub_cancel]
      simpa only [BitVec.add_zero] using readStack 0 128 (by decide)
    · rw [sp, BitVec.add_sub_cancel]
      simpa only [BitVec.add_zero] using writeStack 0 128 (by decide)
    · rw [sp]
      exact readStack 128 8 (by decide)
  have image : LinkedImage (routineAddress base .chaCha20) called := by
    refine ⟨exec.keeps_code (call.codeGrants _ block) (call.code _ block), ?_⟩
    change Crypto.Keccak256.CodeLoaded _ (routineAddress base .chaCha20 + BitVec.ofNat 64 xorOffset) _
    rw [← chacha_addresses]
    exact exec.keeps_code (call.codeGrants _ xor) (call.code _ xor)
  have ctrGrant : RegionGrants call.authority false (xorCounterAddress called) 4 := by
    rw [xorCounterAddress, raw .rdx (by decide), args.counter, aead_workspace, BitVec.add_assoc]
    exact readStack 264 4 (by decide)
  have lenGrant : RegionGrants call.authority false (xorCountAddress called) 8 := by
    rw [xorCountAddress, raw .r8 (by decide), args.countPtr, aead_workspace, BitVec.add_assoc]
    exact readStack 272 8 (by decide)
  obtain ⟨tail, replay, body, output, returned, stacked, observed⟩ :=
    aead_xor_call label s site caller resources image (actualEntry.trans (chacha_addresses base))
      ctrGrant lenGrant (cipher_fetch call)
  have savedCheck : ∀ i : Fin 6, savedReg i ≠ .rsp := by decide +kernel
  have savedRegs : ∀ i : Fin 6, inside.regs.get (savedReg i) = s.regs.get (savedReg i) := by
    intro i
    have safe : ∀ i : Fin 6, .rdx ≠ savedReg i ∧ .r10 ≠ savedReg i ∧
        .r8 ≠ savedReg i ∧ .r9 ≠ savedReg i := by decide +kernel
    obtain ⟨a,b,c,d⟩ := safe i
    exact get _ (savedCheck i) a b c d
  exact ⟨tail, prior.append replay, body, entry, output, returned, stacked.trans args.stack,
    fun i => (output.saves i).trans (savedRegs i), observed⟩

end Crypto.Poly1305.X86_64
