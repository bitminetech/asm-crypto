import Proofs.HMACSHA256.EntryAllEqual

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

example (key message : ByteList) (capacity : Nat) :
    (capacity < 96 + message.bytes.size → (hmacSha256 key message capacity).status = 1) ∧
    (96 + message.bytes.size ≤ capacity →
      hmacSha256 key message capacity =
        .ok (EthLib.Cryptography.Hash.Hmac.hmac32 key.bytes message.bytes)
          (hmacInner message (hmacKey key) capacity) ∧ (hmacSha256 key message capacity).status = 0) := by
  obtain ⟨short, full⟩ := hmacSha256_entry_reference key message capacity
  exact ⟨fun h => (short h).2, full⟩

namespace Crypto.HMACSHA256.ARM64.hmac_sha256

open Crypto.ARM64.Imported

example (os : System) : Stateless.Equal (requirements false os) := Crypto.HMACEntry.arm64_scalar_equal os
example (os : System) : Stateless.Equal (requirements true os) := Crypto.HMACEntry.arm64_sha_equal os

example {fast os base} (c : Invocation fast os base) (i : Fin c.input.bytes.size) (j : Fin c.message.bytes.size) :
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0) = BitVec.ofNat 64 c.input.size ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x0) + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x0) + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.cpu.mem.read8 ((c.state.cpu.readReg64 .x0) + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x1) = BitVec.ofNat 64 c.message.size ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x1) + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x1) + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    c.state.cpu.mem.read8 ((c.state.cpu.readReg64 .x1) + BitVec.ofNat 64 (c.message.offset + j.val)) = c.message.bytes[j.val]!.toBitVec ∧
    c.input.size ≤ c.keyExtent ∧ c.message.size ≤ c.messageExtent ∧
    c.input.bytes.size < 2^61 ∧ c.message.bytes.size < 2^61 - 64 ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x2) = BitVec.ofNat 64 c.capacity := by
  let key := c.caller.keyEncoded
  let message := c.caller.messageEncoded
  exact ⟨key.size, key.offset, key.count, key.bytes i, message.size, message.offset, message.count,
    message.bytes j, c.caller.keyFits, c.caller.messageFits, c.caller.keyLength, c.caller.messageLength, c.caller.capacityAt⟩

example (fast : Bool) (os : System) {base} (c d : Invocation fast os base)
    (same : SamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace ∧
      c.Result a ∧ d.Result b ∧ a.cpu.pc = b.cpu.pc :=
  (equal fast os).publicControlAndAddresses c d same envC envD tickC tickD

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ steps : Nat, ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (equal fast os).instructionTiming.2 c

example (fast : Bool) (os : System) {base} (c : Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.cpu.sp = c.state.cpu.sp ∧ out.cpu.pc = c.state.cpu.readReg64 .lr ∧
      out.fpcr = c.state.fpcr ∧ FinishPlatform c.state.cpu out.cpu ∧
      (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = c.state.cpu.readReg64 (savedRegister i.val)) ∧
      (c.capacity < 96 + c.message.bytes.size → out.cpu.readReg64 .x0 = 1#64 ∧
        ∀ p, c.Scope.protected p → ¬ (entrySaved c.state.cpu).Contains p →
          out.cpu.mem.cells p = c.state.cpu.mem.cells p) ∧
      (96 + c.message.bytes.size ≤ c.capacity → out.cpu.readReg64 .x0 = 0#64 ∧
        memoryBytes32 out.cpu.mem (c.state.cpu.readReg64 .x3) =
          (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec) ∧
      c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (equal fast os).concurrentExecution c env tick
  obtain ⟨small, full⟩ := hmacSha256_entry_reference c.input c.message c.capacity
  refine ⟨out, trace, run, result.stack, result.link, result.fpcr, result.platform, result.saved, ?_, ?_, result⟩
  · intro h
    exact ⟨by rw [result.status, (small h).2], result.smallFrame h⟩
  · intro h
    exact ⟨by rw [result.status, (full h).2], result.mac h⟩

end Crypto.HMACSHA256.ARM64.hmac_sha256

namespace Crypto.HMACSHA256.X86_64.hmac_sha256

open X86 Crypto.X86_64 Crypto.ARM64.Imported

example (os : System) : Stateless.Equal (requirements false os) := Crypto.HMACEntry.x86_64_scalar_equal os
example (os : System) : Stateless.Equal (requirements true os) := Crypto.HMACEntry.x86_64_sha_equal os

example {fast os base} (c : Invocation fast os base) (i : Fin c.input.bytes.size) (j : Fin c.message.bytes.size) :
    (byteView c.state.mem).read64 (c.state.regs.get .rdi) = BitVec.ofNat 64 c.input.size ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    (byteView c.state.mem).read8 ((c.state.regs.get .rdi) + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    (byteView c.state.mem).read64 (c.state.regs.get .rsi) = BitVec.ofNat 64 c.message.size ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rsi) + 8#64) = BitVec.ofNat 64 c.message.offset ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rsi) + 16#64) = BitVec.ofNat 64 c.message.bytes.size ∧
    (byteView c.state.mem).read8 ((c.state.regs.get .rsi) + BitVec.ofNat 64 (c.message.offset + j.val)) = c.message.bytes[j.val]!.toBitVec ∧
    c.input.size ≤ c.keyExtent ∧ c.message.size ≤ c.messageExtent ∧
    c.input.bytes.size < 2^61 ∧ c.message.bytes.size < 2^61 - 64 ∧
    c.state.mem.readSize .q (c.state.regs.get .rdx) = BitVec.ofNat 64 c.capacity := by
  let key := c.caller.encodedKey
  let message := c.caller.encodedMessage
  exact ⟨key.size, key.offset, key.count, key.bytes i, message.size, message.offset, message.count,
    message.bytes j, c.caller.keyFits, c.caller.messageFits, c.caller.keyLength, c.caller.messageLength, c.caller.capacityAt⟩

example (fast : Bool) (os : System) {base} (c d : Invocation fast os base)
    (same : SamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace ∧
      c.Result a ∧ d.Result b ∧ a.rip = b.rip :=
  (equal fast os).publicControlAndAddresses c d same envC envD tickC tickD

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ steps : Nat, steps = entryInstructionCount fast os base c.state c.input c.message c.capacity ∧
      ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (equal fast os).instructionTiming.2 c

example (fast : Bool) (os : System) {base} (c : Invocation fast os base)
    (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.regs.get .rsp = c.state.regs.get .rsp + 8#64 ∧ out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp) ∧
      FinishSHAPlatform out = FinishSHAPlatform c.state ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.state.regs.get (savedReg i)) ∧
      (c.capacity < 96 + c.message.bytes.size → out.regs.get .rax = 1#64 ∧
        ∀ p, c.Scope.protected p → ¬ (entrySaved c.state).Contains p →
          out.mem.read p = c.state.mem.read p) ∧
      (96 + c.message.bytes.size ≤ c.capacity → out.regs.get .rax = 0#64 ∧
        memoryBytes32 (byteView out.mem) (c.state.regs.get .rcx) =
          (EthLib.Cryptography.Hash.Hmac.hmac32 c.input.bytes c.message.bytes).map UInt8.toBitVec) ∧
      c.Result out := by
  obtain ⟨out, trace, run, result⟩ := (equal fast os).concurrentExecution c env tick
  obtain ⟨small, full⟩ := hmacSha256_entry_reference c.input c.message c.capacity
  refine ⟨out, trace, run, result.stack, result.link, result.platform, result.registers, ?_, ?_, result⟩
  · intro h
    exact ⟨by rw [result.status, (small h).2], result.failure h⟩
  · intro h
    exact ⟨by rw [result.status, (full h).2], result.digest h⟩

end Crypto.HMACSHA256.X86_64.hmac_sha256
