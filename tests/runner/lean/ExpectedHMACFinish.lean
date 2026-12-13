import Proofs.HMACSHA256.FinishAllEqual

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

namespace Crypto.HMACSHA256.ARM64.hmac_finish

open Crypto.ARM64.Imported

example (os : System) : Stateless.Equal (requirements false os) := Crypto.HMACFinish.arm64_scalar_equal os
example (os : System) : Stateless.Equal (requirements true os) := Crypto.HMACFinish.arm64_sha_equal os

example {fast os base} (c : Invocation fast os base) (i : Fin c.inner.bytes.size) (j : Fin 64) :
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0) = BitVec.ofNat 64 c.inner.size ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0 + 8#64) = BitVec.ofNat 64 c.inner.offset ∧
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0 + 16#64) = BitVec.ofNat 64 c.inner.bytes.size ∧
    c.state.cpu.mem.read8 (c.state.cpu.readReg64 .x0 + BitVec.ofNat 64 (c.inner.offset + i.val)) =
      c.inner.bytes[i.val]!.toBitVec ∧
    c.state.cpu.mem.read8 (c.state.cpu.readReg64 .x1 + BitVec.ofNat 64 j.val) = c.key[j.val].toBitVec ∧
    c.inner.size ≤ c.extent ∧ c.inner.bytes.size < 2^61 :=
  ⟨c.caller.typed.size, c.caller.typed.offset, c.caller.typed.count, c.caller.typed.bytes i,
    c.caller.keyAt j, c.caller.accessible, c.caller.lengthBound⟩

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.cpu.pc = c.state.cpu.readReg64 .lr ∧
      out.cpu.sp = c.state.cpu.sp ∧ out.cpu.readReg64 .x0 = 0#64 ∧ out.fpcr = c.state.fpcr ∧
      (∀ i : Fin 12, out.cpu.readReg64 (savedRegister i.val) = c.state.cpu.readReg64 (savedRegister i.val)) ∧
      FinishPlatform c.state.cpu out.cpu ∧
      memoryBytes32 out.cpu.mem (c.state.cpu.readReg64 .x2) =
        (EthLib.Cryptography.Hash.Sha256.hash32
          (EthLib.Cryptography.Hash.Hmac.xorPad (EthLib.Base.packBytes c.key) EthLib.Cryptography.Hash.Hmac.OPAD ++
            EthLib.Cryptography.Hash.Sha256.hash c.inner.bytes)).map UInt8.toBitVec := by
  obtain ⟨out, trace, run, fpcr, result, _⟩ := Crypto.HMACFinish.arm64_framed fast os c env tick
  exact ⟨out, trace, run, result.pc, result.stack, result.status, fpcr, result.saved, result.platform, result.digest⟩

example (fast : Bool) (os : System) {base} (c d : Invocation fast os base)
    (same : FinishPublic c.state.cpu d.state.cpu c.inner d.inner)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace ∧ c.Result a ∧ d.Result b :=
  (equal fast os).publicControlAndAddresses c d same envC envD tickC tickD

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ steps : Nat, ∀ (d : Invocation fast os base)
      (_ : FinishPublic c.state.cpu d.state.cpu c.inner d.inner) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (equal fast os).instructionTiming.2 c

example {fast os base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out bodyOut, ∃ body : ProfileFinishBody fast os base
        ⟨enteredState c.state.cpu 224#64, c.state.fpcr⟩ bodyOut c.inner c.key,
      c.Execution env tick out body.trace ∧ body.trace.length = 47 + body.innerTrace.length + body.outerTrace.length := by
  obtain ⟨out, bodyOut, body, run, owned, _, _, steps⟩ := profile_finish_scheduled c.caller env tick
  exact ⟨out, bodyOut, body, ⟨run, owned⟩, steps⟩

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ out trace, FinishSerialSteps fast os base c.state trace out ∧ c.Result out ∧
      ∀ p, ¬ (profileFinishWorkspace fast c.state.cpu).Contains p →
        ¬ (finishMac c.state.cpu).Contains p → out.cpu.mem.cells p = c.state.cpu.mem.cells p :=
  ((equal fast os).referenceAndSafety c).2

end Crypto.HMACSHA256.ARM64.hmac_finish

namespace Crypto.HMACSHA256.X86_64.hmac_finish

open X86 Crypto.X86_64
open Crypto.ARM64.Imported (memoryBytes32)

example (os : System) : Stateless.Equal (requirements false os) := Crypto.HMACFinish.x86_64_scalar_equal os
example (os : System) : Stateless.Equal (requirements true os) := Crypto.HMACFinish.x86_64_sha_equal os

example {fast os base} (c : Invocation fast os base) (i : Fin c.inner.bytes.size) (j : Fin 64) :
    (byteView c.state.mem).read64 (c.state.regs.get .rdi) = BitVec.ofNat 64 c.inner.size ∧
    (byteView c.state.mem).read64 (c.state.regs.get .rdi + 8#64) = BitVec.ofNat 64 c.inner.offset ∧
    (byteView c.state.mem).read64 (c.state.regs.get .rdi + 16#64) = BitVec.ofNat 64 c.inner.bytes.size ∧
    c.state.mem.read (c.state.regs.get .rdi + BitVec.ofNat 64 (c.inner.offset + i.val)) =
      c.inner.bytes[i.val]!.toBitVec ∧
    c.state.mem.read (c.state.regs.get .rsi + BitVec.ofNat 64 j.val) = c.key[j.val].toBitVec ∧
    c.inner.size ≤ c.extent ∧ c.inner.bytes.size < 2^61 :=
  ⟨c.caller.typed.size, c.caller.typed.offset, c.caller.typed.count,
    (byteView_read _ _).symm.trans (c.caller.typed.bytes i), c.caller.keyAt j,
    c.caller.accessible, c.caller.lengthBound⟩

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧ out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp) ∧
      out.regs.get .rsp = c.state.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64 ∧
      (∀ i : Fin 6, out.regs.get (savedReg i) = c.state.regs.get (savedReg i)) ∧
      FinishSHAPlatform out = FinishSHAPlatform c.state ∧
      memoryBytes32 (byteView out.mem) (c.state.regs.get .rdx) =
        (EthLib.Cryptography.Hash.Sha256.hash32
          (EthLib.Cryptography.Hash.Hmac.xorPad (EthLib.Base.packBytes c.key) EthLib.Cryptography.Hash.Hmac.OPAD ++
            EthLib.Cryptography.Hash.Sha256.hash c.inner.bytes)).map UInt8.toBitVec := by
  obtain ⟨out, trace, run⟩ := (equal fast os).concurrentExecution c env tick
  exact ⟨out, trace, run, run.result.pc, run.result.stack, run.result.status, run.result.saved,
    run.platform, run.result.digest⟩

example (fast : Bool) (os : System) {base} (c d : Invocation fast os base) (same : SamePublic c d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, c.Execution envC tickC a trace ∧ d.Execution envD tickD b trace :=
  (equal fast os).publicControlAndAddresses c d same envC envD tickC tickD

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ steps : Nat,
      steps = 50 + finishHashSteps fast c.inner + finishHashSteps fast (hmacOuter c.key (sha256 c.inner).2) ∧
        ∀ (d : Invocation fast os base) (_ : SamePublic c d) (env : d.Environment) (tick : Nat),
          ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (equal fast os).instructionTiming.2 c

example (fast : Bool) (os : System) {base} (c : Invocation fast os base) :
    ∃ out, ProfileFinishSerial fast os base c.state out c.inner c.key c.extent c.authority :=
  ((equal fast os).referenceAndSafety c).2

end Crypto.HMACSHA256.X86_64.hmac_finish
