import Proofs.ChaCha20AeadEncrypt

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open Crypto.Baseline Crypto.Reference
open Crypto.ChaCha20 (readBytes)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Poly1305.ARM64 (aeadResultExtent)
open EthLib.Cryptography.ChaCha20Poly1305 (encrypt)
open EthLib.Base (packBytes)

private theorem sealOfEncrypt {key nonce text aad cap ciphertext tag}
    (room : 40 + text.bytes.size ≤ cap)
    (encrypted : encrypt key nonce aad.bytes text.bytes = .ok (ciphertext, tag)) :
    chacha20AeadEncrypt key nonce text aad cap = .ok ⟨cap, 24, ciphertext ++ packBytes tag⟩ := by
  have fit : ¬cap < chachaSealRequired text.bytes := by unfold chachaSealRequired; omega
  simp [chacha20AeadEncrypt, fit, encrypted]

private theorem sealHasValue {key nonce text aad cap returnWord}
    (room : 40 + text.bytes.size ≤ cap)
    (status : (chacha20AeadEncrypt key nonce text aad cap).status = some returnWord) :
    ∃ ciphertext tag, encrypt key nonce aad.bytes text.bytes = .ok (ciphertext, tag) := by
  have fit : ¬cap < chachaSealRequired text.bytes := by unfold chachaSealRequired; omega
  cases encrypted : encrypt key nonce aad.bytes text.bytes with
  | ok packet => exact ⟨packet.1, packet.2, rfl⟩
  | error error => simp [chacha20AeadEncrypt, fit, encrypted, ChaCha20AeadResult.status] at status

private theorem shortSeal {key nonce text aad cap} (short : cap < 40 + text.bytes.size) :
    chacha20AeadEncrypt key nonce text aad cap = .bufferTooSmall := by
  have fit : cap < chachaSealRequired text.bytes := by unfold chachaSealRequired; omega
  simp [chacha20AeadEncrypt, fit]

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (blockPlatform savedVector)

example : Stateless.Equal Crypto.AeadEncrypt.X86_64.chacha20_aead_encrypt.requirements :=
  Crypto.AeadEncrypt.X86_64.chacha20_aead_encrypt.equal

example {base} (c : EncryptInvocation base) :
    c.cpu.rip = routineAddress base (aeadRoutine .seal) ∧
    aeadKey c.cpu = ⟨c.cpu.regs.get .rdi, 32⟩ ∧
    aeadNonce c.cpu = ⟨c.cpu.regs.get .rsi, 12⟩ ∧
    aeadText c.cpu c.text = ⟨c.cpu.regs.get .rdx, c.text.size⟩ ∧
    aeadAad c.cpu c.aad = ⟨c.cpu.regs.get .rcx, c.aad.size⟩ ∧
    aeadOutput c.cpu c.capacity = ⟨c.cpu.regs.get .r8, c.capacity⟩ ∧
    aeadStack c.cpu = ⟨c.cpu.regs.get .rsp - 352#64, 352⟩ ∧
    macLinkRegion c.cpu = ⟨c.cpu.regs.get .rsp, 8⟩ ∧
    encryptSpecification.stepBound c =
      6200 + 160 * c.aad.bytes.size + 160 * c.text.bytes.size +
      2000 * ((c.text.bytes.size + 63) / 64) :=
  ⟨c.pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : EncryptInvocation base) (env : c.Environment) events out
    (run : encryptSpecification.scheduled c env events out) (r : encryptSpecification.result c out) :
    AeadSchedule .seal base c.authority env 0 c.cpu events out ∧
    out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) ∧
    out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64 ∧
    blockPlatform out = blockPlatform c.cpu ∧
    (∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)) ∧
    (∀ reg, savedVector reg = true → out.getXmm reg = c.cpu.getXmm reg) :=
  ⟨run, r.returns, r.stack, r.platform, r.saved, r.vectors⟩

example {base} (c : EncryptInvocation base) out (r : encryptSpecification.result c out)
    (room : 40 + c.text.bytes.size ≤ c.capacity) :
    ∃ ciphertext tag, encrypt (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rdi) 32)
      (readBytes (byteView c.cpu.mem) (c.cpu.regs.get .rsi) 12) c.aad.bytes c.text.bytes = .ok (ciphertext, tag) ∧
    out.regs.get .rax = 0#64 ∧
    EncodedByteList (byteView out.mem) (c.cpu.regs.get .r8) ⟨c.capacity, 24, ciphertext ++ packBytes tag⟩ := by
  have status := r.status
  change (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  obtain ⟨ciphertext, tag, encrypted⟩ := sealHasValue room status
  have reference := sealOfEncrypt room encrypted
  rw [reference] at status
  refine ⟨ciphertext, tag, ?_, BitVec.eq_of_toNat_eq (Option.some.inj status.symm), ?_⟩
  · change encrypt (readBytes (byteView c.cpu.mem) (aeadKey c.cpu).base 32)
      (readBytes (byteView c.cpu.mem) (aeadNonce c.cpu).base 12) _ _ = _
    rw [c.keyEncoding, c.nonceEncoding]
    exact encrypted
  · exact (r.output _ (congrArg ChaCha20AeadResult.output reference)).2

example {base} (c : EncryptInvocation base) out (r : encryptSpecification.result c out)
    (short : c.capacity < 40 + c.text.bytes.size) :
    out.regs.get .rax = 1#64 ∧
    ∀ p, (encryptSpecification.scope c).protected p → ¬(aeadStack c.cpu).Contains p →
      out.mem.read p = c.cpu.mem.read p := by
  have reference := shortSeal (key := c.key) (nonce := c.nonce) (aad := c.aad) short
  have status := r.status
  change (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held outside => ?_⟩
  apply r.frame p held outside
  change aeadResultExtent (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

example {base} (c : EncryptInvocation base) :
    c.text.bytes.size ≤ (2 ^ 32 - 1) * 64 ∧
    8 ≤ c.capacity ∧ c.capacity < 2 ^ 64 ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .r8) = BitVec.ofNat 64 c.capacity :=
  ⟨c.counter, c.capacityHeader, c.capacityFits, c.capacityEncoding⟩

example {base} (c : EncryptInvocation base) out (r : encryptSpecification.result c out)
    (room : 40 + c.text.bytes.size ≤ c.capacity)
    (p : BitVec 64) (held : (encryptSpecification.scope c).protected p)
    (outside : ¬(aeadStack c.cpu).Contains p)
    (unused : 40 + c.text.bytes.size ≤ (p - (c.cpu.regs.get .r8)).toNat) :
    out.mem.read p = c.cpu.mem.read p := by
  apply r.frame p held outside
  change aeadResultExtent (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  have status := r.status
  change (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  obtain ⟨ciphertext, tag, encrypted⟩ := sealHasValue room status
  have size := EthLib.Cryptography.ChaCha20Poly1305.encrypt_size _ _ _ _ _ _ encrypted
  rw [sealOfEncrypt room encrypted]
  change 24 + (ciphertext ++ packBytes tag).size ≤ _
  rw [ByteArray.size_append, EthLib.Base.size_packBytes, size]
  change _ ≤ (p - (c.cpu.regs.get .r8)).toNat
  omega

example {base} (a b : EncryptInvocation base) (envA : a.Environment) (envB : b.Environment)
    (same : encryptSpecification.samePublic a b) :
    ∃ outA outB events cost, cost = events.length ∧
    AeadSchedule .seal base a.authority envA 0 a.cpu events outA ∧
    AeadSchedule .seal base b.authority envB 0 b.cpu events outB := by
  obtain ⟨left, right, events, cost, runA, runB⟩ :=
    Crypto.AeadEncrypt.X86_64.chacha20_aead_encrypt.equal.instructionTiming a b envA envB same ()
  exact ⟨left, right, events, cost, runA.2,
    runA.1, runB.1⟩

end Crypto.Poly1305.X86_64

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (FramedState)

example : Stateless.Equal Crypto.AeadEncrypt.ARM64.chacha20_aead_encrypt.requirements :=
  Crypto.AeadEncrypt.ARM64.chacha20_aead_encrypt.equal

example {base} (c : EncryptInvocation base) :
    c.call.cpu.pc = (aeadRoutine .seal).address base ∧
    aeadKey c.call.cpu = ⟨c.call.cpu.readReg64 .x0, 32⟩ ∧
    aeadNonce c.call.cpu = ⟨c.call.cpu.readReg64 .x1, 12⟩ ∧
    aeadTextRegion c.call.cpu c.call.text = ⟨c.call.cpu.readReg64 .x2, c.call.text.size⟩ ∧
    aeadAadRegion c.call.cpu c.call.aad = ⟨c.call.cpu.readReg64 .x3, c.call.aad.size⟩ ∧
    aeadOutputRegion c.call.cpu c.call.capacity = ⟨c.call.cpu.readReg64 .x4, c.call.capacity⟩ ∧
    aeadStack c.call.cpu = ⟨c.call.cpu.sp - 464#64, 464⟩ ∧
    encryptSpecification.stepBound c =
      2746 + 90 * c.call.aad.bytes.size + 90 * c.call.text.bytes.size +
      1515 * ((c.call.text.bytes.size + 63) / 64) :=
  ⟨c.call.pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : EncryptInvocation base) (env : c.call.Environment) events out
    (run : encryptSpecification.scheduled c env events out) (r : encryptSpecification.result c out) :
    AeadSchedule base env 0 c.call.cpu events out.cpu ∧
    FramedAeadSchedule base env 0 ⟨c.call.cpu, c.fpcr⟩ events out ∧
    out.cpu.pc = c.call.cpu.readReg64 .lr ∧ out.cpu.sp = c.call.cpu.sp ∧
    out.cpu.readReg64 .x18 = c.call.cpu.readReg64 .x18 ∧
    out.cpu.vregs = c.call.cpu.vregs ∧ out.cpu.fpsr = c.call.cpu.fpsr ∧
    out.cpu.tpidrEl0 = c.call.cpu.tpidrEl0 ∧ out.fpcr = c.fpcr :=
  ⟨run.1, run.2, r.1.returns, r.1.abi.stack,
    congrFun r.1.abi.nonvolatile ⟨0, by decide⟩, r.1.abi.vectors, r.1.abi.fpsr, r.1.abi.threadPointer, r.2⟩

example {base} (c : EncryptInvocation base) out (r : encryptSpecification.result c out)
    (room : 40 + c.call.text.bytes.size ≤ c.call.capacity) :
    ∃ ciphertext tag, encrypt (readBytes c.call.cpu.mem (c.call.cpu.readReg64 .x0) 32)
      (readBytes c.call.cpu.mem (c.call.cpu.readReg64 .x1) 12) c.call.aad.bytes c.call.text.bytes = .ok (ciphertext, tag) ∧
    out.cpu.readReg64 .x0 = 0#64 ∧
    EncodedByteList out.cpu.mem (c.call.cpu.readReg64 .x4) ⟨c.call.capacity, 24, ciphertext ++ packBytes tag⟩ := by
  have status := r.1.status
  change (chacha20AeadEncrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  obtain ⟨ciphertext, tag, encrypted⟩ := sealHasValue room status
  have reference := sealOfEncrypt room encrypted
  rw [reference] at status
  refine ⟨ciphertext, tag, ?_, BitVec.eq_of_toNat_eq (Option.some.inj status.symm), ?_⟩
  · change encrypt (readBytes c.call.cpu.mem (aeadKey c.call.cpu).base 32)
      (readBytes c.call.cpu.mem (aeadNonce c.call.cpu).base 12) _ _ = _
    rw [c.call.keyEncoding, c.call.nonceEncoding]
    exact encrypted
  · exact (r.1.output _ (congrArg ChaCha20AeadResult.output reference)).2

example {base} (c : EncryptInvocation base) out (r : encryptSpecification.result c out)
    (short : c.call.capacity < 40 + c.call.text.bytes.size) :
    out.cpu.readReg64 .x0 = 1#64 ∧
    ∀ p, (encryptSpecification.scope c).protected p → ¬(aeadStack c.call.cpu).Contains p →
      out.cpu.mem.cells p = c.call.cpu.mem.cells p := by
  have reference := shortSeal (key := c.call.key) (nonce := c.call.nonce) (aad := c.call.aad) short
  have status := r.1.status
  change (chacha20AeadEncrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held outside => ?_⟩
  apply r.1.unchanged p held outside
  change aeadResultExtent (chacha20AeadEncrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

example {base} (c : EncryptInvocation base) :
    c.call.text.bytes.size ≤ (2 ^ 32 - 1) * 64 ∧
    8 ≤ c.call.capacity ∧ c.call.capacity < 2 ^ 64 ∧
    c.call.cpu.mem.read64 (c.call.cpu.readReg64 .x4) = BitVec.ofNat 64 c.call.capacity :=
  ⟨c.call.counter, c.call.capacityHeader, c.call.capacityFits, c.call.capacityEncoding⟩

example {base} (c : EncryptInvocation base) out (r : encryptSpecification.result c out)
    (room : 40 + c.call.text.bytes.size ≤ c.call.capacity)
    (p : BitVec 64) (held : (encryptSpecification.scope c).protected p)
    (outside : ¬(aeadStack c.call.cpu).Contains p)
    (unused : 40 + c.call.text.bytes.size ≤ (p - (c.call.cpu.readReg64 .x4)).toNat) :
    out.cpu.mem.cells p = c.call.cpu.mem.cells p := by
  apply r.1.unchanged p held outside
  change aeadResultExtent (chacha20AeadEncrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity) ≤ _
  have status := r.1.status
  change (chacha20AeadEncrypt c.call.key c.call.nonce c.call.text c.call.aad c.call.capacity).status = _ at status
  obtain ⟨ciphertext, tag, encrypted⟩ := sealHasValue room status
  have size := EthLib.Cryptography.ChaCha20Poly1305.encrypt_size _ _ _ _ _ _ encrypted
  rw [sealOfEncrypt room encrypted]
  change 24 + (ciphertext ++ packBytes tag).size ≤ _
  rw [ByteArray.size_append, EthLib.Base.size_packBytes, size]
  omega

example {base} (a b : EncryptInvocation base) (envA : a.call.Environment) (envB : b.call.Environment)
    (same : encryptSpecification.samePublic a b) :
    ∃ outA outB events cost, cost = events.length ∧
    FramedAeadSchedule base envA 0 ⟨a.call.cpu, a.fpcr⟩ events outA ∧
    FramedAeadSchedule base envB 0 ⟨b.call.cpu, b.fpcr⟩ events outB := by
  obtain ⟨left, right, events, cost, runA, runB⟩ :=
    Crypto.AeadEncrypt.ARM64.chacha20_aead_encrypt.equal.instructionTiming a b envA envB same ()
  exact ⟨left, right, events, cost, runA.2.2,
    runA.2.1, runB.2.1⟩

end Crypto.Poly1305.ARM64

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64.SailPort (Machine OpSchedule StateAgrees SystemRegistersAgree polyInstruction)

example : Stateless.Equal Crypto.AeadEncrypt.RISCV64.chacha20_aead_encrypt.requirements :=
  Crypto.AeadEncrypt.RISCV64.chacha20_aead_encrypt.equal

example {base} (c : EncryptInvocation base) :
    c.cpu.pc = routineAddress base (aeadRoutine .seal) ∧
    aeadKey c.cpu = ⟨c.cpu.reg 10#5, 32⟩ ∧
    aeadNonce c.cpu = ⟨c.cpu.reg 11#5, 12⟩ ∧
    aeadText c.cpu c.text = ⟨c.cpu.reg 12#5, c.text.size⟩ ∧
    aeadAad c.cpu c.aad = ⟨c.cpu.reg 13#5, c.aad.size⟩ ∧
    aeadOutput c.cpu c.capacity = ⟨c.cpu.reg 14#5, c.capacity⟩ ∧
    aeadStack c.cpu = ⟨c.cpu.reg 2#5 - 544#64, 544⟩ ∧
    encryptSailTransfer.specification.stepBound c =
      6000 + 160 * c.aad.bytes.size + 160 * c.text.bytes.size +
      1901 * ((c.text.bytes.size + 63) / 64) :=
  ⟨c.pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {base} (c : EncryptInvocation base) (env : EncryptSailEnvironment c) events out
    (run : encryptSailTransfer.specification.scheduled c env events out) (r : encryptSailTransfer.specification.result c out) :
    AeadSchedule .seal base env.legacy.schedule 0 c.cpu events out.1 ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0
      env.machine c.cpu events out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2 ∧
    out.1.pc = c.cpu.reg 1#5 ∧ out.1.reg 2#5 = c.cpu.reg 2#5 ∧
    out.1.reg 3#5 = c.cpu.reg 3#5 ∧ out.1.reg 4#5 = c.cpu.reg 4#5 ∧
    (∀ i : Fin 13, out.1.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) :=
  ⟨run.1.1, run.2.1, run.2.2.1, run.2.2.2, r.returns, r.stack, r.globalPointer, r.threadPointer, r.saved⟩

example {base} (c : EncryptInvocation base) out (r : encryptSailTransfer.specification.result c out)
    (room : 40 + c.text.bytes.size ≤ c.capacity) :
    ∃ ciphertext tag, encrypt (readBytes c.cpu.mem (c.cpu.reg 10#5) 32)
      (readBytes c.cpu.mem (c.cpu.reg 11#5) 12) c.aad.bytes c.text.bytes = .ok (ciphertext, tag) ∧
    out.1.reg 10#5 = 0#64 ∧
    EncodedByteList out.1.mem (c.cpu.reg 14#5) ⟨c.capacity, 24, ciphertext ++ packBytes tag⟩ := by
  have status := r.status
  change (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  obtain ⟨ciphertext, tag, encrypted⟩ := sealHasValue room status
  have reference := sealOfEncrypt room encrypted
  rw [reference] at status
  refine ⟨ciphertext, tag, ?_, BitVec.eq_of_toNat_eq (Option.some.inj status.symm), ?_⟩
  · change encrypt (readBytes c.cpu.mem (aeadKey c.cpu).base 32)
      (readBytes c.cpu.mem (aeadNonce c.cpu).base 12) _ _ = _
    rw [c.keyEncoding, c.nonceEncoding]
    exact encrypted
  · exact (r.output _ (congrArg ChaCha20AeadResult.output reference)).2

example {base} (c : EncryptInvocation base) out (r : encryptSailTransfer.specification.result c out)
    (short : c.capacity < 40 + c.text.bytes.size) :
    out.1.reg 10#5 = 1#64 ∧
    ∀ p, (encryptSailTransfer.specification.scope c).protected p → ¬(aeadStack c.cpu).Contains p →
      out.1.mem.cells p = c.cpu.mem.cells p := by
  have reference := shortSeal (key := c.key) (nonce := c.nonce) (aad := c.aad) short
  have status := r.status
  change (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  rw [reference] at status
  refine ⟨BitVec.eq_of_toNat_eq (Option.some.inj status.symm), fun p held outside => ?_⟩
  apply r.frame p held outside
  change aeadResultExtent (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  rw [reference]
  exact Nat.zero_le _

example {base} (c : EncryptInvocation base) :
    c.text.bytes.size ≤ (2 ^ 32 - 1) * 64 ∧
    8 ≤ c.capacity ∧ c.capacity < 2 ^ 64 ∧
    c.cpu.mem.read64 (c.cpu.reg 14#5) = BitVec.ofNat 64 c.capacity :=
  ⟨c.counter, c.capacityHeader, c.capacityFits, c.capacityEncoding⟩

example {base} (c : EncryptInvocation base) out (r : encryptSailTransfer.specification.result c out)
    (room : 40 + c.text.bytes.size ≤ c.capacity)
    (p : BitVec 64) (held : (encryptSailTransfer.specification.scope c).protected p)
    (outside : ¬(aeadStack c.cpu).Contains p)
    (unused : 40 + c.text.bytes.size ≤ (p - (c.cpu.reg 14#5)).toNat) :
    out.1.mem.cells p = c.cpu.mem.cells p := by
  apply r.frame p held outside
  change aeadResultExtent (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity) ≤ _
  have status := r.status
  change (chacha20AeadEncrypt c.key c.nonce c.text c.aad c.capacity).status = _ at status
  obtain ⟨ciphertext, tag, encrypted⟩ := sealHasValue room status
  have size := EthLib.Cryptography.ChaCha20Poly1305.encrypt_size _ _ _ _ _ _ encrypted
  rw [sealOfEncrypt room encrypted]
  change 24 + (ciphertext ++ packBytes tag).size ≤ _
  rw [ByteArray.size_append, EthLib.Base.size_packBytes, size]
  change _ ≤ (p - (c.cpu.reg 14#5)).toNat
  omega

example {base} (a b : EncryptInvocation base) (envA : EncryptSailEnvironment a) (envB : EncryptSailEnvironment b)
    (same : encryptSailTransfer.specification.samePublic a b) :
    ∃ (outA outB : CPU × Machine) (events : List (List Access)) (cost : Nat), cost = events.length ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses envA.legacy.schedule 0
      envA.machine a.cpu events outA.2 outA.1 ∧
    OpSchedule polyInstruction Op.width Op.step Op.accesses envB.legacy.schedule 0
      envB.machine b.cpu events outB.2 outB.1 := by
  obtain ⟨left, right, events, cost, runA, runB⟩ :=
    Crypto.AeadEncrypt.RISCV64.chacha20_aead_encrypt.equal.instructionTiming a b envA envB same ()
  exact ⟨left, right, events, cost, runA.1.2.2,
    runA.2.1, runB.2.1⟩

end Crypto.Poly1305.RISCV64
