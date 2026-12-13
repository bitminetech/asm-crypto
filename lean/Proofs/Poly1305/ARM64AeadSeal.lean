import Proofs.Poly1305.ARM64AeadOutput

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance appended_bytes)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside frameMem savedRegister)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base (packBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Tag)

def copyTagMemory (m : Arm64.Memory) (source target : Word) : Arm64.Memory :=
  writeWords m target (fun i => if i = 0 then m.read64 source else m.read64 (source + 8#64)) 2

theorem tag_storage (m : Arm64.Memory) (src dst : Word) :
    copyTagMemory m src dst = (m.write64 dst (m.read64 src)).write64 (dst + 8#64) (m.read64 (src + 8#64)) := by
  simp only [copyTagMemory, writeWords, Nat.reduceMul, BitVec.add_zero, if_pos rfl,
    if_neg (by decide : 1 ≠ 0)]
  rfl

theorem copied_tag (m : Arm64.Memory) (src dst : Word) :
    readBytes (copyTagMemory m src dst) dst 16 = readBytes m src 16 := by
  have lo := writeWords_word m dst (fun i => if i = 0 then m.read64 src else m.read64 (src + 8#64))
    2 0 (by decide) (by decide)
  have hi := writeWords_word m dst (fun i => if i = 0 then m.read64 src else m.read64 (src + 8#64))
    2 1 (by decide) (by decide)
  change (copyTagMemory m src dst).read64 (dst + 0#64) = m.read64 src at lo
  change (copyTagMemory m src dst).read64 (dst + 8#64) = m.read64 (src + 8#64) at hi
  rw [BitVec.add_zero] at lo
  calc
    _ = EthLib.Base.ByteOrder.toLE 16 (EthLib.Base.ByteOrder.ofLE (readBytes (copyTagMemory m src dst) dst 16)) :=
      read128_encode _ _
    _ = EthLib.Base.ByteOrder.toLE 16 (EthLib.Base.ByteOrder.ofLE (readBytes m src 16)) := by
      rw [read128_words, read128_words, lo, hi]
    _ = _ := (read128_encode m src).symm

theorem aead_saved_word {base mode} (call : AeadInvocation base mode) {m : Arm64.Memory}
    (saved : AeadSavedFrame call.cpu m) (i : Fin 12) :
    m.read64 (call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = call.cpu.readReg64 (savedRegister i.val) := by
  have frame : (frameMem call.cpu 96#64).read64 (call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.readReg64 (savedRegister i.val) := writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine (read64_eq_of_cells _ (fun j => ?_)).trans frame
  rw [aead_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact saved (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)

theorem frame_header_capacity {base mode} (call : AeadInvocation base mode) {m : Arm64.Memory}
    (safe : ∀ i < 8, m.cells (call.cpu.readReg64 .x4 + BitVec.ofNat 64 i) =
      call.cpu.mem.cells (call.cpu.readReg64 .x4 + BitVec.ofNat 64 i)) :
    m.read64 (call.cpu.readReg64 .x4) = BitVec.ofNat 64 call.capacity :=
  (read64_eq_of_cells _ (fun i => safe i.val i.isLt)).trans call.capacityEncoding

theorem payload_beyond_tag (p : Word) (n i : Nat) (fits : 40 + n < 2 ^ 64) (inside : i < n) :
    16 ≤ (p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 n)).toNat := by
  rw [bv_add_sub_add_left]
  change 16 ≤ (2 ^ 64 - n % 2 ^ 64 + i % 2 ^ 64) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  omega

structure SealOutputTrace {base} (call : AeadInvocation base .seal) (events : List InstructionObservation) : Prop where
  trace : ∃ s,
    events = Crypto.HMACSHA256.ARM64.decodedEvents sealOutput s ∧ s.pc = LinkedRoutine.seal.address base + 0x110#64 ∧
    s.sp = aeadWorkspace call.cpu ∧ s.readReg64 .x23 = call.cpu.readReg64 .x4 ∧
    sealTagTarget s = call.cpu.readReg64 .x4 + 24#64 + BitVec.ofNat 64 call.text.bytes.size ∧
    s.mem.canRead (s.sp + 144#64) 8 = true ∧ s.mem.canRead (s.sp + 152#64) 8 = true ∧
    s.mem.canWrite (sealTagTarget s) 8 = true ∧ s.mem.canWrite (sealTagTarget s + 8#64) 8 = true ∧
    s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true ∧ s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem aead_finish_seal {base block ciphertext s first} (call : AeadInvocation base .seal)
    (prior : AeadReplay base call.cpu first s) (ready : AeadTagState call block ciphertext s)
    (accepts : gatesRead .seal call.text.bytes.size call.capacity = none) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ events.length = 10 ∧ AeadExitReady call out ∧ SealOutputTrace call events := by
  let expected := expectedTag call ciphertext
  let p := call.cpu.readReg64 .x4
  let n := ciphertext.size
  let tail := p + 24#64 + BitVec.ofNat 64 n
  let updated := ciphertext ++ packBytes expected
  have used : 40 + call.text.bytes.size ≤ call.capacity := (aead_accepted accepts).2
  have nAt : n = call.text.bytes.size := ready.state.size
  have countRef : cipherLength call = n := nAt.symm
  have room : 40 + n ≤ call.capacity := by rw [nAt]; exact used
  have smallCapacity := call.capacityFits
  have length : updated.size = n + 16 := by
    change (ciphertext ++ packBytes expected).size = ciphertext.size + 16
    rw [ByteArray.size_append]
    exact congrArg (ciphertext.size + ·) (Vector.size_toArray expected)
  have fits : 40 + n < 2 ^ 64 := room.trans_lt smallCapacity
  have target : s.readReg64 .x23 = p := ready.state.regs ⟨4, by decide⟩
  have count : s.readReg64 .x24 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [ready.state.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    exact nAt.symm
  have cipher : s.readReg64 .x25 = p + 24#64 := ready.state.pointer
  have tailArg : sealTagTarget s = tail := by rw [sealTagTarget, cipher, count]
  have lo : s.mem.canRead (s.sp + 144#64) 8 = true := by
    rw [ready.state.stack, ← aeadTagAddr, aead_tag_address]
    exact prior.keeps_read _ _ (call.stack_canRead 336 8 (by decide))
  have hi : s.mem.canRead (s.sp + 152#64) 8 = true := by
    rw [ready.state.stack, aead_workspace, BitVec.add_assoc]
    exact prior.keeps_read _ _ (call.stack_canRead 344 8 (by decide))
  have tailWrite (i : Nat) (h : i + 8 ≤ 16) :
      s.mem.canWrite (tail + BitVec.ofNat 64 i) 8 = true := by
    dsimp only [tail]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact aead_output_canWrite call prior (24 + (n + i)) 8 (by omega)
  have tailLo : s.mem.canWrite (sealTagTarget s) 8 = true := by
    rw [tailArg]
    simpa only [BitVec.add_zero] using tailWrite 0 (by decide)
  have tailHi : s.mem.canWrite (sealTagTarget s + 8#64) 8 = true := by
    rw [tailArg]
    exact tailWrite 8 (by decide)
  have offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true := by
    rw [target]
    exact aead_output_canWrite call prior 8 8 (by omega)
  have size : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true := by
    rw [target]
    exact aead_output_canWrite call prior 16 8 (by omega)
  obtain ⟨mem, zero, sp, next, running⟩ := seal_output_effect s lo hi tailLo tailHi offset size
  let out := runDecoded sealOutput s
  let tagged := copyTagMemory s.mem (aeadTagAddr call.cpu) tail
  have actual : out.mem = aeadOutputHeader tagged p (BitVec.ofNat 64 updated.size) := by
    have digit : BitVec.ofNat 64 updated.size = BitVec.ofNat 64 n + 16#64 := by rw [length, BitVec.ofNat_add]
    have source : s.sp + 144#64 = aeadTagAddr call.cpu := congrArg (· + 144#64) ready.state.stack
    have sourceHi : s.sp + 152#64 = aeadTagAddr call.cpu + 8#64 := by rw [← source, BitVec.add_assoc]; rfl
    calc
      out.mem = sealOutputMemory s := mem
      _ = aeadOutputHeader ((s.mem.write64 (sealTagTarget s) (s.mem.read64 (s.sp + 144#64))).write64
          (sealTagTarget s + 8#64) (s.mem.read64 (s.sp + 152#64))) (s.readReg64 .x23) (s.readReg64 .x24 + 16#64) := rfl
      _ = aeadOutputHeader tagged p (BitVec.ofNat 64 updated.size) := by
        rw [tailArg, target, count, sourceHi, source, digit, show tagged = _ from tag_storage _ _ _]
  obtain ⟨events, replay, body⟩ := prior.fragment (r := .seal) aead_fragments_checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ready.pc (call.code .seal (by simp [aeadRoutines, aeadRoutine])) (running.trans ready.state.live)
  have pre (a : Word) (h : 40 + n ≤ (a - p).toNat) : tagged.cells a = s.mem.cells a := by
    have d : 16 ≤ (a - tail).toNat := by
      dsimp only [tail]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, copy_offset_distance _ _ (24 + n) (by omega)]
      omega
    exact writeWords_outside _ _ _ 2 _ d
  have memoryCap : tagged.read64 p = BitVec.ofNat 64 call.capacity := by
    apply frame_header_capacity call
    intro i hi
    let a := p + BitVec.ofNat 64 i
    have offset : (a - p).toNat = i := by
      dsimp only [a]
      rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have entry : s.mem.cells a = call.cpu.mem.cells a := by
      apply ready.state.frame a (capacity_untouched call i (by omega))
      intro _
      rw [countRef]
      change n ≤ (p + BitVec.ofNat 64 i - (p + 24#64)).toNat
      rw [bv_add_sub_add_left]
      change n ≤ (2 ^ 64 - 24 + i % 2 ^ 64) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      omega
    refine (writeWords_outside _ _ _ 2 a ?_).trans entry
    change 16 ≤ (p + BitVec.ofNat 64 i - (p + 24#64 + BitVec.ofNat 64 n)).toNat
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
    change 16 ≤ (2 ^ 64 - (24 + n) % 2 ^ 64 + i % 2 ^ 64) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : 24 + n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    omega
  have beforeCipher : messageAt s.mem (p + 24#64) n = ciphertext := ready.state.bytes.symm
  have keptCipher : messageAt tagged (p + 24#64) n = ciphertext := by
    rw [← beforeCipher]
    apply messageAt_congr
    intro i hi
    apply read8_of_cell
    exact writeWords_outside _ _ _ 2 _ (payload_beyond_tag _ _ _ fits hi)
  have appended : messageAt tagged (p + 24#64) updated.size = updated := by
    have tagBytes := (copied_tag s.mem (aeadTagAddr call.cpu) tail).trans ready.tag
    have tailMsg : messageAt tagged tail 16 = packBytes expected := congrArg (fun v : Vector UInt8 16 => (⟨v.toArray⟩ : ByteArray)) tagBytes
    have cipherExt := messageAt_extract tagged (p + 24#64) updated.size 0 n
    have tailExt := messageAt_extract tagged (p + 24#64) updated.size n updated.size
    rw [Nat.min_eq_left (by rw [length]; omega : n ≤ updated.size), Nat.sub_zero, BitVec.add_zero, keptCipher] at cipherExt
    have tailSize : updated.size - n = 16 := by omega
    rw [Nat.min_self, tailSize, tailMsg] at tailExt
    have joined := ByteArray.extract_eq_extract_append_extract (a := messageAt tagged (p + 24#64) updated.size)
      (i := 0) (k := updated.size) n (by omega) (by rw [length]; omega)
    rw [show (messageAt tagged (p + 24#64) updated.size).extract 0 updated.size =
      messageAt tagged (p + 24#64) updated.size by simpa only [messageAt_size] using
        (ByteArray.extract_zero_size (b := messageAt tagged (p + 24#64) updated.size)),
      cipherExt, tailExt] at joined
    exact joined
  have expectedRef : aeadReference call = .ok ⟨call.capacity, 24, updated⟩ := by
    have len := AeadMode.valid_lengths .seal call.aad.bytes call.text.bytes call.aad_count_fits call.counter
    apply seal_from_calls call.key call.nonce call.text call.aad call.capacity (by
      unfold Crypto.Reference.chachaSealRequired
      omega) len ciphertext (ready.state.sealReference rfl) expected rfl
  have framed (a : Word) (h : 40 + n ≤ (a - p).toNat) : out.mem.cells a = s.mem.cells a := by
    rw [actual, header_frame, pre a h]
    rw [copy_offset_distance _ _ 8 (by omega)]
    omega
  have returned : out.pc = LinkedRoutine.seal.address base + 312#64 := by
    rw [next, ready.pc, BitVec.add_assoc]
    rfl
  refine ⟨out, events, replay, body.event_count, ⟨returned, sp.trans ready.state.stack, running.trans ready.state.live,
    by rw [expectedRef, zero]; rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro bytes eq
    rw [expectedRef] at eq
    injection eq with same
    subst bytes
    rw [actual]
    exact ⟨output_layout _ _ (by omega), encoded_output_header _ _ _ _ memoryCap (by omega) appended⟩
  · intro a stackAway outputAway
    rw [expectedRef] at outputAway
    change 24 + updated.size ≤ (a - p).toNat at outputAway
    have away : 40 + n ≤ (a - p).toNat := by omega
    rw [framed a away]
    apply ready.state.frame a stackAway
    intro _
    change cipherLength call ≤ (a - (p + 24#64)).toNat
    rw [copy_offset_distance _ _ 24 (by omega)]
    rw [countRef]
    omega
  · apply aead_saved_word call
    intro i hi
    change out.mem.cells _ = _
    rw [framed _ ((by omega : 40 + n ≤ call.capacity).trans (stack_exterior_output call (352 + i) (by omega)))]
    exact ready.state.saved i hi

  · exact ⟨s, body.decoded_events, ready.pc, ready.state.stack, target,
      by rw [tailArg]; change tail = _; dsimp only [tail, p]; rw [nAt], lo, hi, tailLo, tailHi, offset, size⟩

end Crypto.Poly1305.ARM64
