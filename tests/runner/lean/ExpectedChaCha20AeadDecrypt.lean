import Proofs.ChaCha20AeadDecrypt

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open Crypto.Baseline Crypto.Reference
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Poly1305.ARM64 (aeadResultExtent)
open EthLib.Cryptography.ChaCha20Poly1305 (decrypt)
open EthLib.Cryptography.ChaCha20Poly1305 (crypt crypt_size checkLengths poly1305Key macData)

private def validTag (key : EthLib.Cryptography.ChaCha20Poly1305.Key)
    (nonce : EthLib.Cryptography.ChaCha20Poly1305.Nonce) (aad sealed : ByteArray) : Prop :=
  EthLib.Cryptography.ChaCha20Poly1305.poly1305 (poly1305Key key nonce)
    (macData aad (sealedCiphertext sealed)) = sealedTag sealed

private theorem sealedCiphertextSize (sealed : ByteArray) :
    (sealedCiphertext sealed).size = sealed.size - 16 := by
  simp [sealedCiphertext, ByteArray.size_extract]

private theorem upstreamLengths {sealed aad : ByteArray}
    (aadFits : aad.size < 2 ^ 64) (cipherFits : sealed.size - 16 ≤ (2 ^ 32 - 1) * 64) :
    checkLengths aad.size (sealedCiphertext sealed).size = .ok () := by
  rw [sealedCiphertextSize]
  exact Crypto.Poly1305.AeadMode.valid_lengths .openPacket aad sealed aadFits cipherFits

private theorem openValue {key nonce sealed aad cap}
    (hasTag : 16 ≤ sealed.bytes.size) (room : 24 + (sealed.bytes.size - 16) ≤ cap)
    (aadFits : aad.bytes.size < 2 ^ 64) (cipherFits : sealed.bytes.size - 16 ≤ (2 ^ 32 - 1) * 64)
    (auth : validTag key nonce aad.bytes sealed.bytes) :
    ∃ plaintext, decrypt key nonce aad.bytes (sealedCiphertext sealed.bytes) (sealedTag sealed.bytes) =
      .ok plaintext ∧ plaintext.size = sealed.bytes.size - 16 ∧
      chacha20AeadDecrypt key nonce sealed aad cap = .ok ⟨cap, 24, plaintext⟩ := by
  have lengths := upstreamLengths aadFits cipherFits
  have counter : ¬ 2 ^ 32 < (1 : UInt32).toNat + ((sealedCiphertext sealed.bytes).size + 63) / 64 := by
    rw [sealedCiphertextSize]
    exact Nat.not_lt.mpr (Crypto.Poly1305.cipher_chunks_count _ cipherFits)
  have cipher : ∃ plaintext, crypt key 1 nonce (sealedCiphertext sealed.bytes) = .ok plaintext := by
    unfold crypt
    rw [if_neg counter]
    exact ⟨_, rfl⟩
  obtain ⟨plaintext, plain⟩ := cipher
  have opened : decrypt key nonce aad.bytes (sealedCiphertext sealed.bytes) (sealedTag sealed.bytes) = .ok plaintext := by
    unfold decrypt validTag at *
    simp only [lengths, bind, Except.bind, if_pos auth, plain]
  refine ⟨plaintext, opened, (crypt_size _ _ _ _ _ plain).trans (sealedCiphertextSize _), ?_⟩
  simp [chacha20AeadDecrypt, Nat.not_lt.mpr hasTag, chachaOpenRequired, Nat.not_lt.mpr room, opened]

private theorem shortOpen {key nonce sealed aad cap} (hasTag : 16 ≤ sealed.bytes.size)
    (short : cap < 24 + (sealed.bytes.size - 16)) :
    chacha20AeadDecrypt key nonce sealed aad cap = .bufferTooSmall := by
  simp [chacha20AeadDecrypt, Nat.not_lt.mpr hasTag, chachaOpenRequired, short]

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (blockPlatform savedVector)

example : Stateless.Equal Crypto.AeadDecrypt.X86_64.chacha20_aead_decrypt.requirements :=
  Crypto.AeadDecrypt.X86_64.chacha20_aead_decrypt.equal

example {base} (c : DecryptInvocation base) :
    c.cpu.rip = routineAddress base (aeadRoutine .openPacket) ∧
    aeadKey c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    aeadNonce c.cpu = ⟨c.cpu.regs.get .rsi, 12⟩ ∧
    aeadText c.cpu c.text = ⟨c.cpu.regs.get .rdx, c.text.size⟩ ∧
    aeadAad c.cpu c.aad = ⟨c.cpu.regs.get .rcx, c.aad.size⟩ ∧
    aeadOutput c.cpu c.capacity = ⟨c.cpu.regs.get .r8, c.capacity⟩ ∧
    aeadStack c.cpu = ⟨c.cpu.regs.get .rsp - 352#64, 352⟩ ∧
    macLinkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    decryptSpecification.stepBound c =
      6200 + 160 * c.aad.bytes.size + 160 * (c.text.bytes.size - 16) +
      2000 * (((c.text.bytes.size - 16) + 63) / 64) :=
  ⟨c.pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : DecryptInvocation base) :
    EncodedByteList (byteView c.cpu.mem) (c.cpu.regs.get .rdx) c.text ∧
    EncodedByteList (byteView c.cpu.mem) (c.cpu.regs.get .rcx) c.aad ∧
    (∀ r ∈ ([.rdi, .rsi, .rdx, .rcx, .r8] : List GPR), (c.cpu.regs.get r).toNat % 8 = 0) :=
  ⟨c.textEncoding, c.aadEncoding, c.inputsAlign⟩

example {base} (c : DecryptInvocation base) (env : c.Environment) events out
    (run : decryptSpecification.scheduled c env events out) (r : decryptSpecification.result c out) :
    AeadSchedule .openPacket base c.authority env 0 c.cpu events out ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    blockPlatform out = blockPlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    (∀ reg, savedVector reg = true → out.getXmm reg = c.cpu.getXmm reg) :=
  ⟨run, r.returns, r.stack, r.platform, r.saved, r.vectors⟩

example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size)
    (room : 24 + (c.text.bytes.size - 16) ≤ c.capacity)
    (auth : validTag c.key c.nonce c.aad.bytes c.text.bytes) :
    ∃ plaintext, decrypt (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32)
      (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rsi) 12) c.aad.bytes (sealedCiphertext c.text.bytes) (sealedTag c.text.bytes) = .ok plaintext ∧
    plaintext.size = c.text.bytes.size - 16 ∧
    out.regs.get .rax = 0#64 ∧
    EncodedByteList (byteView out.mem) (c.cpu.regs.get .r8) ⟨c.capacity, 24, plaintext⟩ := by
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  obtain ⟨plaintext, decrypted, size, reference⟩ := openValue hasTag room (show c.aad.bytes.size < 2 ^ 64 from c.proofView.aad_count_fits) c.counter auth
  rw [reference] at status
  refine ⟨plaintext, ?_, size, BitVec.eq_of_toNat_eq (Option.some.inj status.symm), ?_⟩
  · change decrypt (readBytes (byteView c.cpu.mem) (aeadKey c.cpu).base 32)
      (readBytes (byteView c.cpu.mem) (aeadNonce c.cpu).base 12) _ _ _ = _
    rw [c.keyEncoding, c.nonceEncoding]
    exact decrypted
  · exact (r.output _ (congrArg ChaCha20AeadResult.output reference)).2

example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size)
    (short : c.capacity < 24 + (c.text.bytes.size - 16)) :
    out.regs.get .rax = 1#64 ∧
    ∀ p, (aeadOutput c.cpu c.capacity).Contains p →
      out.mem.read p = c.cpu.mem.read p := by
  have reference := shortOpen (key := c.key) (nonce := c.nonce) (aad := c.aad) hasTag short
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.frame p (.inr (.inr held)) (fun inStack => c.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

/-- Truncated input takes precedence over the capacity and tag. -/
example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (truncated : c.text.bytes.size < 16) :
    out.regs.get .rax = 6#64 ∧
    ∀ p, (aeadOutput c.cpu c.capacity).Contains p →
      out.mem.read p = c.cpu.mem.read p := by
  have reference := chacha20_open_short c.key c.nonce c.text c.aad c.capacity truncated
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.frame p (.inr (.inr held)) (fun inStack => c.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

/-- With a complete tag and sufficient capacity, a tag mismatch rejects without changing any output byte. -/
example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size) (room : 24 + (c.text.bytes.size - 16) ≤ c.capacity)
    (badTag : ¬ validTag c.key c.nonce c.aad.bytes c.text.bytes) :
    out.regs.get .rax = 6#64 ∧
    ∀ p, (aeadOutput c.cpu c.capacity).Contains p →
      out.mem.read p = c.cpu.mem.read p := by
  have reference := chacha20_open_bad_tag c.key c.nonce c.text c.aad c.capacity
    hasTag room (upstreamLengths (show c.aad.bytes.size < 2 ^ 64 from c.proofView.aad_count_fits) c.counter) badTag
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.frame p (.inr (.inr held)) (fun inStack => c.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

example {base} (c : DecryptInvocation base) :
    c.text.bytes.size - 16 ≤ (2 ^ 32 - 1) * 64 ∧
    8 ≤ c.capacity ∧ c.capacity < 2 ^ 64 ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .r8) = BitVec.ofNat 64 c.capacity :=
  ⟨c.counter, c.capacityHeader, c.capacityFits, c.capacityEncoding⟩

example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size)
    (room : 24 + (c.text.bytes.size - 16) ≤ c.capacity)
    (auth : validTag c.key c.nonce c.aad.bytes c.text.bytes)
    (p : BitVec 64) (held : (decryptSpecification.scope c).protected p)
    (outside : ¬(aeadStack c.cpu).Contains p)
    (unused : 24 + (c.text.bytes.size - 16) ≤ (p - (c.cpu.regs.get .r8)).toNat) :
    out.mem.read p = c.cpu.mem.read p := by
  apply r.frame p held outside
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  obtain ⟨plaintext, _, size, reference⟩ := openValue hasTag room (show c.aad.bytes.size < 2 ^ 64 from c.proofView.aad_count_fits) c.counter auth
  rw [reference]
  change 24 + plaintext.size ≤ _
  rwa [size]

example {base} (a b : DecryptInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : decryptSpecification.samePublic a b) :
    ∃ outA outB events cost, cost = events.length ∧
    AeadSchedule .openPacket base a.authority envA 0 a.cpu events outA ∧
    AeadSchedule .openPacket base b.authority envB 0 b.cpu events outB := by
  obtain ⟨left, right, events, cost, runA, runB⟩ :=
    Crypto.AeadDecrypt.X86_64.chacha20_aead_decrypt.equal.instructionTiming a b envA envB same ()
  exact ⟨left, right, events, cost, runA.2,
    runA.1, runB.1⟩


example {base} (a b : DecryptInvocation base) (envA : a.Environment) (envB : b.Environment)
    (layout : SameAeadLayout a.proofView b.proofView)
    (hasTag : 16 ≤ a.text.bytes.size) (room : 24 + (a.text.bytes.size - 16) ≤ a.capacity)
    (authenticated : validTag a.key a.nonce a.aad.bytes a.text.bytes)
    (rejected : ¬ validTag b.key b.nonce b.aad.bytes b.text.bytes) :
    ∃ outA outB tagged compared afterA afterB,
      AeadSchedule .openPacket base a.authority envA 0 a.cpu (tagged ++ compared ++ afterA) outA ∧
      AeadSchedule .openPacket base b.authority envB 0 b.cpu (tagged ++ compared ++ afterB) outB ∧
      AeadTagTrace a.proofView tagged ∧
      (∃ entry : Cpu, compared = observations verifyTag entry ∧
        entry.rip = routineAddress base .openPacket + 0x12b#64 ∧
        (Crypto.ChaCha20.X86_64.execute verifyTag entry).rip = routineAddress base .openPacket + 0x157#64) ∧
      (∃ entry : Cpu, compared = observations verifyTag entry ∧
        entry.rip = routineAddress base .openPacket + 0x12b#64 ∧
        (Crypto.ChaCha20.X86_64.execute verifyTag entry).rip = routineAddress base .openPacket + 0x1a2#64) := by
  have pass : expectedTag a.proofView (sealedCiphertext a.proofView.text.bytes) =
      sealedTag a.proofView.text.bytes := authenticated
  have fail : expectedTag b.proofView (sealedCiphertext b.proofView.text.bytes) ≠
      sealedTag b.proofView.text.bytes := rejected
  have gates : aeadGate .openPacket a.text.bytes.size a.capacity = none := by
    simp [aeadGate, openGateStatus, Nat.not_lt.mpr hasTag, Nat.not_lt.mpr room]
  obtain ⟨outA, _, runA, _, traceA, _⟩ := decrypt_scheduled a envA
  obtain ⟨outB, _, runB, _, traceB, _⟩ := decrypt_scheduled b envB
  obtain ⟨tagged, compared, afterA, afterB, preA, _, compareA, compareB, eqA, eqB⟩ :=
    traceA.openPrefix layout gates traceB
  refine ⟨outA, outB, tagged, compared, afterA, afterB, eqA ▸ runA, eqB ▸ runB, preA, ?_, ?_⟩
  · obtain ⟨entry, events, pc, next⟩ := compareA.branch
    rw [if_pos pass] at next
    exact ⟨entry, events, pc, next⟩
  · obtain ⟨entry, events, pc, next⟩ := compareB.branch
    rw [if_neg fail] at next
    exact ⟨entry, events, pc, next⟩

end Crypto.Poly1305.X86_64

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (FramedState)

example : Stateless.Equal Crypto.AeadDecrypt.ARM64.chacha20_aead_decrypt.requirements :=
  Crypto.AeadDecrypt.ARM64.chacha20_aead_decrypt.equal

example {base} (c : DecryptInvocation base) :
    c.call.cpu.pc = (aeadRoutine .openPacket).address base ∧
    aeadKey c.call.cpu = ⟨c.call.cpu.readReg64 .x0, 32⟩ ∧
    aeadNonce c.call.cpu = ⟨c.call.cpu.readReg64 .x1, 12⟩ ∧
    aeadTextRegion c.call.cpu c.call.text = ⟨c.call.cpu.readReg64 .x2, c.call.text.size⟩ ∧
    aeadAadRegion c.call.cpu c.call.aad = ⟨c.call.cpu.readReg64 .x3, c.call.aad.size⟩ ∧
    aeadOutputRegion c.call.cpu c.call.capacity = ⟨c.call.cpu.readReg64 .x4, c.call.capacity⟩ ∧
    aeadStack c.call.cpu = ⟨c.call.cpu.sp - 464#64, 464⟩ ∧
    decryptSpecification.stepBound c =
      2746 + 90 * c.call.aad.bytes.size + 90 * (c.call.text.bytes.size - 16) +
      1515 * (((c.call.text.bytes.size - 16) + 63) / 64) :=
  ⟨c.call.pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : DecryptInvocation base) :
    EncodedByteList c.call.cpu.mem (c.call.cpu.readReg64 .x2) c.call.text ∧
    EncodedByteList c.call.cpu.mem (c.call.cpu.readReg64 .x3) c.call.aad ∧
    (∀ i : Fin 5, (c.call.cpu.readReg64 (.gpr (BitVec.ofNat 5 i.val))).toNat % 8 = 0) :=
  ⟨c.call.textEncoding, c.call.aadEncoding, c.call.inputsAlign⟩

example {base} (c : DecryptInvocation base) (env : c.call.Environment) events out
    (run : decryptSpecification.scheduled c env events out) (r : decryptSpecification.result c out) :
    AeadSchedule base env 0 c.call.cpu events out.cpu ∧
    FramedAeadSchedule base env 0 ⟨c.call.cpu, c.fpcr⟩ events out ∧
    out.cpu.pc = c.call.cpu.readReg64 .lr ∧ out.cpu.sp = c.call.cpu.sp ∧
    out.cpu.readReg64 .x18 = c.call.cpu.readReg64 .x18 ∧
    out.cpu.vregs = c.call.cpu.vregs ∧ out.cpu.fpsr = c.call.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.call.cpu.tpidrEl0 ∧ out.fpcr = c.fpcr :=
  ⟨run.1, run.2, r.1.returns, r.1.abi.stack,
    congrFun r.1.abi.nonvolatile ⟨0, by decide⟩, r.1.abi.vectors, r.1.abi.fpsr, r.1.abi.threadPointer, r.2⟩

example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.call.text.bytes.size)
    (room : 24 + (c.call.text.bytes.size - 16) ≤ c.call.capacity)
    (auth : validTag c.call.key c.call.nonce c.call.aad.bytes c.call.text.bytes) :
    ∃ plaintext, decrypt (readBytes c.call.cpu.mem (c.call.cpu.readReg64 .x0) 32)
      (readBytes c.call.cpu.mem (c.call.cpu.readReg64 .x1) 12) c.call.aad.bytes (sealedCiphertext c.call.text.bytes) (sealedTag c.call.text.bytes) = .ok plaintext ∧
    plaintext.size = c.call.text.bytes.size - 16 ∧
    out.cpu.readReg64 .x0 = 0#64 ∧
    EncodedByteList out.cpu.mem (c.call.cpu.readReg64 .x4) ⟨c.call.capacity, 24, plaintext⟩ := by
  have status := r.1.status
  change (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  obtain ⟨plaintext, decrypted, size, reference⟩ := openValue hasTag room c.call.aad_count_fits c.call.counter auth
  rw [reference] at status
  refine ⟨plaintext, ?_, size, BitVec.eq_of_toNat_eq (Option.some.inj status.symm), ?_⟩
  · change decrypt (readBytes c.call.cpu.mem (aeadKey c.call.cpu).base 32)
      (readBytes c.call.cpu.mem (aeadNonce c.call.cpu).base 12) _ _ _ = _
    rw [c.call.keyEncoding, c.call.nonceEncoding]
    exact decrypted
  · exact (r.1.output _ (congrArg ChaCha20AeadResult.output reference)).2

example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.call.text.bytes.size)
    (short : c.call.capacity < 24 + (c.call.text.bytes.size - 16)) :
    out.cpu.readReg64 .x0 = 1#64 ∧
    ∀ p, (aeadOutputRegion c.call.cpu c.call.capacity).Contains p →
      out.cpu.mem.cells p = c.call.cpu.mem.cells p := by
  have reference := shortOpen (key := c.call.key) (nonce := c.call.nonce) (aad := c.call.aad) hasTag short
  have status := r.1.status
  change (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.1.unchanged p (.inr (.inr held)) (fun inStack => c.call.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

/-- Truncated input takes precedence over the capacity and tag. -/
example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (truncated : c.call.text.bytes.size < 16) :
    out.cpu.readReg64 .x0 = 6#64 ∧
    ∀ p, (aeadOutputRegion c.call.cpu c.call.capacity).Contains p →
      out.cpu.mem.cells p = c.call.cpu.mem.cells p := by
  have reference := chacha20_open_short c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity truncated
  have status := r.1.status
  change (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.1.unchanged p (.inr (.inr held)) (fun inStack => c.call.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

/-- With a complete tag and sufficient capacity, a tag mismatch rejects without changing any output byte. -/
example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.call.text.bytes.size) (room : 24 + (c.call.text.bytes.size - 16) ≤ c.call.capacity)
    (badTag : ¬ validTag c.call.key c.call.nonce c.call.aad.bytes c.call.text.bytes) :
    out.cpu.readReg64 .x0 = 6#64 ∧
    ∀ p, (aeadOutputRegion c.call.cpu c.call.capacity).Contains p →
      out.cpu.mem.cells p = c.call.cpu.mem.cells p := by
  have reference := chacha20_open_bad_tag c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity
    hasTag room (upstreamLengths c.call.aad_count_fits c.call.counter) badTag
  have status := r.1.status
  change (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.1.unchanged p (.inr (.inr held)) (fun inStack => c.call.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

example {base} (c : DecryptInvocation base) :
    c.call.text.bytes.size - 16 ≤ (2 ^ 32 - 1) * 64 ∧
    8 ≤ c.call.capacity ∧ c.call.capacity < 2 ^ 64 ∧
    c.call.cpu.mem.read64 (c.call.cpu.readReg64 .x4) = BitVec.ofNat 64 c.call.capacity :=
  ⟨c.call.counter, c.call.capacityHeader, c.call.capacityFits, c.call.capacityEncoding⟩

example {base} (c : DecryptInvocation base) out (r : decryptSpecification.result c out)
    (hasTag : 16 ≤ c.call.text.bytes.size)
    (room : 24 + (c.call.text.bytes.size - 16) ≤ c.call.capacity)
    (auth : validTag c.call.key c.call.nonce c.call.aad.bytes c.call.text.bytes)
    (p : BitVec 64) (held : (decryptSpecification.scope c).protected p)
    (outside : ¬(aeadStack c.call.cpu).Contains p)
    (unused : 24 + (c.call.text.bytes.size - 16) ≤ (p - (c.call.cpu.readReg64 .x4)).toNat) :
    out.cpu.mem.cells p = c.call.cpu.mem.cells p := by
  apply r.1.unchanged p held outside
  change aeadResultExtent (chacha20AeadDecrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity) ≤ _
  obtain ⟨plaintext, _, size, reference⟩ := openValue hasTag room c.call.aad_count_fits c.call.counter auth
  rw [reference]
  change 24 + plaintext.size ≤ _
  rwa [size]

example {base} (a b : DecryptInvocation base) (envA : a.call.Environment) (envB : b.call.Environment)
    (same : decryptSpecification.samePublic a b) :
    ∃ outA outB events cost, cost = events.length ∧
    FramedAeadSchedule base envA 0 ⟨a.call.cpu, a.fpcr⟩ events outA ∧
    FramedAeadSchedule base envB 0 ⟨b.call.cpu, b.fpcr⟩ events outB := by
  obtain ⟨left, right, events, cost, runA, runB⟩ :=
    Crypto.AeadDecrypt.ARM64.chacha20_aead_decrypt.equal.instructionTiming a b envA envB same ()
  exact ⟨left, right, events, cost, runA.2.2,
    runA.2.1, runB.2.1⟩


example {base} (a b : DecryptInvocation base) (envA : a.call.Environment) (envB : b.call.Environment)
    (layout : SameAeadLayout a.call b.call)
    (hasTag : 16 ≤ a.call.text.bytes.size)
    (room : 24 + (a.call.text.bytes.size - 16) ≤ a.call.capacity)
    (authenticated : validTag a.call.key a.call.nonce a.call.aad.bytes a.call.text.bytes)
    (rejected : ¬ validTag b.call.key b.call.nonce b.call.aad.bytes b.call.text.bytes) :
    ∃ outA outB key cipher aad data lengths emit compared afterA afterB,
      AeadKeyTrace a.call key ∧ CiphertextSetupTrace a.call cipher ∧ AeadAadTrace a.call aad ∧
      AeadDataTrace a.call data ∧ AeadLengthsTrace a.call lengths ∧ AeadEmitTrace a.call emit ∧
      VerifyTagTrace a.call compared (decide (acceptsTag a.call)) ∧
      (let head := aeadGateEvents a.call ++ key ++ cipher ++ aad ++ data ++ lengths ++ emit ++ compared.dropLast
       FramedAeadSchedule base envA 0 ⟨a.call.cpu, a.fpcr⟩ (head ++ [branchEvent (LinkedRoutine.openPacket.address base + 0x128#64)
         (aeadWorkspace a.call.cpu) (LinkedRoutine.openPacket.address base + 0x12c#64)] ++ afterA) outA ∧
       FramedAeadSchedule base envB 0 ⟨b.call.cpu, b.fpcr⟩ (head ++ [branchEvent (LinkedRoutine.openPacket.address base + 0x128#64)
         (aeadWorkspace b.call.cpu) (LinkedRoutine.openPacket.address base + 0x164#64)] ++ afterB) outB) := by
  have pass : acceptsTag a.call := authenticated
  have fail : ¬ acceptsTag b.call := rejected
  have gates : gatesRead .openPacket a.call.text.bytes.size a.call.capacity = none := by
    simp [gatesRead, Crypto.Poly1305.AeadMode.minimumCapacity, Nat.not_lt.mpr hasTag, Nat.not_lt.mpr room]
  obtain ⟨outA, _, runA, _, _, traceA, _⟩ := aead_scheduled a.call envA
  obtain ⟨outB, _, runB, _, _, traceB, _⟩ := aead_scheduled b.call envB
  obtain ⟨key, cipher, aad, data, lengths, emit, compared, comparedB, afterA, afterB,
    keyRun, cipherRun, aadRun, dataRun, lengthsRun, emitRun, comparison, comparisonB, _, eqA, eqB⟩ :=
    traceA.openPrefix layout gates traceB
  have branchA := comparison.disclosureEvent
  have branchB := comparisonB.disclosureEvent
  rw [decide_eq_true pass] at branchA
  rw [decide_eq_false fail] at branchB
  simp only [branchA, branchB, if_true, Bool.false_eq_true, if_false, Option.toList_some,
    List.append_assoc] at eqA eqB
  refine ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, key, cipher, aad, data, lengths, emit, compared, afterA, afterB,
    keyRun, cipherRun, aadRun, dataRun, lengthsRun, emitRun, comparison,
    ?_, ?_⟩
  · simpa only [List.append_assoc] using eqA ▸ runA.framed a.fpcr
  · simpa only [List.append_assoc] using eqB ▸ runB.framed b.fpcr

end Crypto.Poly1305.ARM64

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction)

example : Stateless.Equal Crypto.AeadDecrypt.RISCV64.chacha20_aead_decrypt.requirements :=
  Crypto.AeadDecrypt.RISCV64.chacha20_aead_decrypt.equal

example {base} (c : DecryptInvocation base) :
    c.cpu.pc = routineAddress base (aeadRoutine .openPacket) ∧
    aeadKey c.cpu = ⟨c.cpu.reg 10#5, 32⟩ ∧
    aeadNonce c.cpu = ⟨c.cpu.reg 11#5, 12⟩ ∧
    aeadText c.cpu c.text = ⟨c.cpu.reg 12#5, c.text.size⟩ ∧
    aeadAad c.cpu c.aad = ⟨c.cpu.reg 13#5, c.aad.size⟩ ∧
    aeadOutput c.cpu c.capacity = ⟨c.cpu.reg 14#5, c.capacity⟩ ∧
    aeadStack c.cpu = ⟨c.cpu.reg 2#5 - 544#64, 544⟩ ∧
    decryptSailTransfer.specification.stepBound c =
      6000 + 160 * c.aad.bytes.size + 160 * (c.text.bytes.size - 16) +
      1901 * (((c.text.bytes.size - 16) + 63) / 64) :=
  ⟨c.pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : DecryptInvocation base) :
    EncodedByteList c.cpu.mem (c.cpu.reg 12#5) c.text ∧
    EncodedByteList c.cpu.mem (c.cpu.reg 13#5) c.aad ∧
    (c.cpu.reg 10#5).toNat % 8 = 0 ∧ (c.cpu.reg 11#5).toNat % 8 = 0 ∧
    (c.cpu.reg 12#5).toNat % 8 = 0 ∧ (c.cpu.reg 13#5).toNat % 8 = 0 ∧
    (c.cpu.reg 14#5).toNat % 8 = 0 :=
  ⟨c.textEncoding, c.aadEncoding, c.keyAlign, c.nonceAlign, c.textAlign, c.aadAlign, c.outputAlign⟩

example {base} (c : DecryptInvocation base) (env : DecryptSailEnvironment c) events out
    (run : decryptSailTransfer.specification.scheduled c env events out) (r : decryptSailTransfer.specification.result c out) :
    AeadSchedule .openPacket base env.legacy.schedule 0 c.cpu events out.1 ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0
      env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
    out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.1.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) :=
  ⟨run.1.1, run.2.1, run.2.2.1, run.2.2.2, r.returns, r.stack, r.globalPointer, r.threadPointer, r.saved⟩

example {base} (c : DecryptInvocation base) out (r : decryptSailTransfer.specification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size)
    (room : 24 + (c.text.bytes.size - 16) ≤ c.capacity)
    (auth : validTag c.key c.nonce c.aad.bytes c.text.bytes) :
    ∃ plaintext, decrypt (readBytes c.cpu.mem (c.cpu.reg 10#5) 32)
      (readBytes c.cpu.mem (c.cpu.reg 11#5) 12) c.aad.bytes (sealedCiphertext c.text.bytes) (sealedTag c.text.bytes) = .ok plaintext ∧
    plaintext.size = c.text.bytes.size - 16 ∧
    out.1.reg 10#5 = 0#64 ∧
    EncodedByteList out.1.mem (c.cpu.reg 14#5) ⟨c.capacity, 24, plaintext⟩ := by
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  obtain ⟨plaintext, decrypted, size, reference⟩ := openValue hasTag room (show c.aad.bytes.size < 2 ^ 64 from c.proofView.aad_count_fits) c.counter auth
  rw [reference] at status
  refine ⟨plaintext, ?_, size, BitVec.eq_of_toNat_eq (Option.some.inj status.symm), ?_⟩
  · change decrypt (readBytes c.cpu.mem (aeadKey c.cpu).base 32)
      (readBytes c.cpu.mem (aeadNonce c.cpu).base 12) _ _ _ = _
    rw [c.keyEncoding, c.nonceEncoding]
    exact decrypted
  · exact (r.output _ (congrArg ChaCha20AeadResult.output reference)).2

example {base} (c : DecryptInvocation base) out (r : decryptSailTransfer.specification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size)
    (short : c.capacity < 24 + (c.text.bytes.size - 16)) :
    out.1.reg 10#5 = 1#64 ∧
    ∀ p, (aeadOutput c.cpu c.capacity).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p := by
  have reference := shortOpen (key := c.key) (nonce := c.nonce) (aad := c.aad) hasTag short
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.frame p (.inr (.inr held)) (fun inStack => c.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

/-- Truncated input takes precedence over the capacity and tag. -/
example {base} (c : DecryptInvocation base) out (r : decryptSailTransfer.specification.result c out)
    (truncated : c.text.bytes.size < 16) :
    out.1.reg 10#5 = 6#64 ∧
    ∀ p, (aeadOutput c.cpu c.capacity).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p := by
  have reference := chacha20_open_short c.key c.nonce c.text c.aad c.capacity truncated
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.frame p (.inr (.inr held)) (fun inStack => c.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

/-- With a complete tag and sufficient capacity, a tag mismatch rejects without changing any output byte. -/
example {base} (c : DecryptInvocation base) out (r : decryptSailTransfer.specification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size) (room : 24 + (c.text.bytes.size - 16) ≤ c.capacity)
    (badTag : ¬ validTag c.key c.nonce c.aad.bytes c.text.bytes) :
    out.1.reg 10#5 = 6#64 ∧
    ∀ p, (aeadOutput c.cpu c.capacity).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p := by
  have reference := chacha20_open_bad_tag c.key c.nonce c.text c.aad c.capacity
    hasTag room (upstreamLengths (show c.aad.bytes.size < 2 ^ 64 from c.proofView.aad_count_fits) c.counter) badTag
  have status := r.status
  change (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held => ?_⟩
  apply r.frame p (.inr (.inr held)) (fun inStack => c.stackOutput p ⟨inStack, held⟩)
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

example {base} (c : DecryptInvocation base) :
    c.text.bytes.size - 16 ≤ (2 ^ 32 - 1) * 64 ∧
    8 ≤ c.capacity ∧ c.capacity < 2 ^ 64 ∧
    c.cpu.mem.read64 (c.cpu.reg 14#5) = BitVec.ofNat 64 c.capacity :=
  ⟨c.counter, c.capacityHeader, c.capacityFits, c.capacityEncoding⟩

example {base} (c : DecryptInvocation base) out (r : decryptSailTransfer.specification.result c out)
    (hasTag : 16 ≤ c.text.bytes.size)
    (room : 24 + (c.text.bytes.size - 16) ≤ c.capacity)
    (auth : validTag c.key c.nonce c.aad.bytes c.text.bytes)
    (p : BitVec 64) (held : (decryptSailTransfer.specification.scope c).protected p)
    (outside : ¬(aeadStack c.cpu).Contains p)
    (unused : 24 + (c.text.bytes.size - 16) ≤ (p - (c.cpu.reg 14#5)).toNat) :
    out.1.mem.cells p = c.cpu.mem.cells p := by
  apply r.frame p held outside
  change aeadResultExtent (chacha20AeadDecrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  obtain ⟨plaintext, _, size, reference⟩ := openValue hasTag room (show c.aad.bytes.size < 2 ^ 64 from c.proofView.aad_count_fits) c.counter auth
  rw [reference]
  change 24 + plaintext.size ≤ _
  rwa [size]

example {base} (a b : DecryptInvocation base) (envA : DecryptSailEnvironment a) (envB : DecryptSailEnvironment b)
    (same : decryptSailTransfer.specification.samePublic a b) :
    ∃ (outA outB : CPU × Machine) (events : List (List Access)) (cost : Nat), cost = events.length ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses envA.legacy.schedule 0
      envA.machine a.cpu events outA.2 outA.1 ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses envB.legacy.schedule 0
      envB.machine b.cpu events outB.2 outB.1 := by
  obtain ⟨left, right, events, cost, runA, runB⟩ :=
    Crypto.AeadDecrypt.RISCV64.chacha20_aead_decrypt.equal.instructionTiming a b envA envB same ()
  exact ⟨left, right, events, cost, runA.1.2.2,
    runA.2.1, runB.2.1⟩


example {base} (a b : DecryptInvocation base) (envA : DecryptSailEnvironment a)
    (envB : DecryptSailEnvironment b)
    (layout : SameAeadLayout a.proofView b.proofView)
    (hasTag : 16 ≤ a.text.bytes.size) (room : 24 + (a.text.bytes.size - 16) ≤ a.capacity)
    (authenticated : validTag a.key a.nonce a.aad.bytes a.text.bytes)
    (rejected : ¬ validTag b.key b.nonce b.aad.bytes b.text.bytes) :
    ∃ (outA outB : CPU × Machine) (tagged compared afterA afterB : List (List Access)),
      OpSchedule polyInstruction Op.width Op.step Op.accesses envA.legacy.schedule 0
        envA.machine a.cpu (tagged ++ compared ++ afterA) outA.2 outA.1 ∧
      OpSchedule polyInstruction Op.width Op.step Op.accesses envB.legacy.schedule 0
        envB.machine b.cpu (tagged ++ compared ++ afterB) outB.2 outB.1 ∧
      AeadTagTrace a.proofView tagged ∧
      (∃ start branch entry, compared = start ++
          tagLoopObservations (openTagObservations (routineAddress base .openPacket + 0xba#64)
            (aeadTagAddress a.cpu) (tagPayload a.proofView)) 0 16 ++ branch ∧
        branch = observations openTagBranch entry ∧ entry.pc = routineAddress base .openPacket + 0xda#64 ∧
        (execute openTagBranch entry).pc = routineAddress base .openPacket + 0xe0#64) ∧
      (∃ start branch entry, compared = start ++
          tagLoopObservations (openTagObservations (routineAddress base .openPacket + 0xba#64)
            (aeadTagAddress b.cpu) (tagPayload b.proofView)) 0 16 ++ branch ∧
        branch = observations openTagBranch entry ∧ entry.pc = routineAddress base .openPacket + 0xda#64 ∧
        (execute openTagBranch entry).pc = routineAddress base .openPacket + 0x104#64) := by
  have pass : expectedTag a.proofView (sealedCiphertext a.proofView.text.bytes) =
      sealedTag a.proofView.text.bytes := authenticated
  have fail : expectedTag b.proofView (sealedCiphertext b.proofView.text.bytes) ≠
      sealedTag b.proofView.text.bytes := rejected
  have gates : aeadGate .openPacket a.text.bytes.size a.capacity = none := by
    simp [aeadGate, openGateStatus, Nat.not_lt.mpr hasTag, Nat.not_lt.mpr room]
  obtain ⟨outA, _, runA, _, traceA, ownedA⟩ := decrypt_scheduled a envA.legacy
  obtain ⟨outB, _, runB, _, traceB, ownedB⟩ := decrypt_scheduled b envB.legacy
  obtain ⟨sailA, actualA, _, _⟩ := decryptSailTransfer.realize envA ⟨runA, ownedA⟩
  obtain ⟨sailB, actualB, _, _⟩ := decryptSailTransfer.realize envB ⟨runB, ownedB⟩
  obtain ⟨tagged, compared, afterA, afterB, preA, _, compareA, compareB, eqA, eqB⟩ :=
    traceA.openPrefix layout gates traceB
  refine ⟨⟨outA, sailA⟩, ⟨outB, sailB⟩, tagged, compared, afterA, afterB,
    eqA ▸ actualA, eqB ▸ actualB, preA, ?_, ?_⟩
  · obtain ⟨start, branch, shape, _, _, entry, events, pc, next⟩ := compareA.parts
    rw [if_pos pass] at next
    exact ⟨start, branch, entry, shape, events, pc, next⟩
  · obtain ⟨start, branch, shape, _, _, entry, events, pc, next⟩ := compareB.parts
    rw [if_neg fail] at next
    exact ⟨start, branch, entry, shape, events, pc, next⟩

end Crypto.Poly1305.RISCV64
