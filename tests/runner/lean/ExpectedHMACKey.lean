import Proofs.HMACSHA256.KeyAllEqual

/-! The independent HMAC key contract for the thirteen linked profiles.
The arguments originate in the entry-state registers and ByteList memory.
Both schedules may independently vary unrelated memory and secret bytes. -/

open Crypto.Reference Crypto.Baseline Crypto.HMACSHA256
open KeyProfile

namespace Crypto.HMACSHA256.ARM64.hmac_key

open Crypto.ARM64.Imported

example (os : System) : Stateless.Equal (Crypto.HMACKey.armScalarRequirements os) :=
  Crypto.HMACKey.arm64_scalar_equal os

example {os base} (c : ScalarInvocation os base) (i : Fin c.input.bytes.size) :
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0) = BitVec.ofNat 64 c.input.size ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x0) + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x0) + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.cpu.mem.read8 ((c.state.cpu.readReg64 .x0) + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.input.bytes.size < 2^61 :=
  ⟨c.caller.encoded.size, c.caller.encoded.offset, c.caller.encoded.count, c.caller.encoded.bytes i, c.caller.lengthBound⟩

example {os base} (c : ScalarInvocation os base) :
    ∃ out, ProfileSerialSteps false os base c.state out c.input ∧
      out.cpu.pc = c.state.cpu.readReg64 .lr ∧ out.cpu.sp = c.state.cpu.sp ∧
      out.cpu.status = .Running ∧ out.cpu.readReg64 .x0 = 0#64 ∧ out.fpcr = c.state.fpcr ∧
      (∀ j : Fin 12, out.cpu.readReg64 (savedRegister j.val) = c.state.cpu.readReg64 (savedRegister j.val)) ∧
      out.cpu.readReg64 (.gpr 18#5) = c.state.cpu.readReg64 (.gpr 18#5) ∧
      Crypto.ARM64.SHA.PreservedVectors c.state.cpu out.cpu ∧
      out.cpu.fpsr = c.state.cpu.fpsr ∧ out.cpu.tpidrEl0 = c.state.cpu.tpidrEl0 ∧
      (∀ j : Fin 64, out.cpu.mem.read8 (c.state.cpu.readReg64 .x1 + BitVec.ofNat 64 j.val) =
        (EthLib.Cryptography.Hash.Hmac.blockKey c.input.bytes)[j.val]!.toBitVec) ∧
      (∀ p, ¬ (⟨c.state.cpu.sp - 512#64, 512⟩ : Region).Contains p →
        ¬ (⟨c.state.cpu.readReg64 .x1, 64⟩ : Region).Contains p →
        out.cpu.mem.cells p = c.state.cpu.mem.cells p) := by
  obtain ⟨out, run, pc, sp, live, status, control, saved, x18, vectors, fpsr, tls, bytes, frame⟩ := (Crypto.HMACKey.arm64_scalar_equal os).referenceAndSafety.2 c
  refine ⟨out, run, sp, pc, live, status, control, saved, x18, vectors, fpsr, tls, ?_, frame⟩
  intro i
  rw [← Crypto.HMACKey.reference_byte c.input i]
  exact bytes i

example {os base} (c d : ScalarInvocation os base)
    (same : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD :=
  (Crypto.HMACKey.arm64_scalar_equal os).publicControlAndAddresses c d same envC envD tickC tickD

example {os base} (c : ScalarInvocation os base) :
    ∃ steps : Nat, ∀ (d : ScalarInvocation os base) (_ : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (Crypto.HMACKey.arm64_scalar_equal os).instructionTiming.2 c

example {os base} (c : ScalarInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (run : c.Execution env tick out trace) :
    ∀ report ∈ scalarTraceReports trace, CallAccess (profileKeyScope false os base c.state.cpu c.extent) report :=
  (Crypto.HMACKey.arm64_scalar_equal os).permittedDisclosures c env tick run

example (os : System) : Stateless.Equal (Crypto.HMACKey.armSHARequirements os) :=
  Crypto.HMACKey.arm64_sha_equal os

example {os base} (c : AcceleratedInvocation os base) (i : Fin c.input.bytes.size) :
    c.state.cpu.mem.read64 (c.state.cpu.readReg64 .x0) = BitVec.ofNat 64 c.input.size ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x0) + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.cpu.mem.read64 ((c.state.cpu.readReg64 .x0) + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.cpu.mem.read8 ((c.state.cpu.readReg64 .x0) + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.input.bytes.size < 2^61 :=
  ⟨c.caller.encoded.size, c.caller.encoded.offset, c.caller.encoded.count, c.caller.encoded.bytes i, c.caller.lengthBound⟩

example {os base} (c : AcceleratedInvocation os base) :
    ∃ out, ProfileSerialSteps true os base c.state out c.input ∧
      out.cpu.pc = c.state.cpu.readReg64 .lr ∧ out.cpu.sp = c.state.cpu.sp ∧
      out.cpu.status = .Running ∧ out.cpu.readReg64 .x0 = 0#64 ∧ out.fpcr = c.state.fpcr ∧
      (∀ j : Fin 12, out.cpu.readReg64 (savedRegister j.val) = c.state.cpu.readReg64 (savedRegister j.val)) ∧
      out.cpu.readReg64 (.gpr 18#5) = c.state.cpu.readReg64 (.gpr 18#5) ∧
      Crypto.ARM64.SHA.PreservedVectors c.state.cpu out.cpu ∧
      out.cpu.fpsr = c.state.cpu.fpsr ∧ out.cpu.tpidrEl0 = c.state.cpu.tpidrEl0 ∧
      (∀ j : Fin 64, out.cpu.mem.read8 (c.state.cpu.readReg64 .x1 + BitVec.ofNat 64 j.val) =
        (EthLib.Cryptography.Hash.Hmac.blockKey c.input.bytes)[j.val]!.toBitVec) ∧
      (∀ p, ¬ (⟨c.state.cpu.sp - 224#64, 224⟩ : Region).Contains p →
        ¬ (⟨c.state.cpu.readReg64 .x1, 64⟩ : Region).Contains p →
        out.cpu.mem.cells p = c.state.cpu.mem.cells p) := by
  obtain ⟨out, run, pc, sp, live, status, control, saved, x18, vectors, fpsr, tls, bytes, frame⟩ := (Crypto.HMACKey.arm64_sha_equal os).referenceAndSafety.2 c
  refine ⟨out, run, sp, pc, live, status, control, saved, x18, vectors, fpsr, tls, ?_, frame⟩
  intro i
  rw [← Crypto.HMACKey.reference_byte c.input i]
  exact bytes i

example {os base} (c d : AcceleratedInvocation os base)
    (same : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD :=
  (Crypto.HMACKey.arm64_sha_equal os).publicControlAndAddresses c d same envC envD tickC tickD

example {os base} (c : AcceleratedInvocation os base) :
    ∃ steps : Nat, ∀ (d : AcceleratedInvocation os base) (_ : AcceleratedKeySamePublic c.state.cpu d.state.cpu c.input d.input) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (Crypto.HMACKey.arm64_sha_equal os).instructionTiming.2 c

example {os base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (run : c.Execution env tick out trace) :
    ∀ report ∈ traceReports trace, CallAccess (profileKeyScope true os base c.state.cpu c.extent) report :=
  (Crypto.HMACKey.arm64_sha_equal os).permittedDisclosures c env tick run

end Crypto.HMACSHA256.ARM64.hmac_key

namespace Crypto.HMACSHA256.X86_64.hmac_key

open X86 Crypto.X86_64

example (os : System) : Stateless.Equal (Crypto.HMACKey.x86ScalarRequirements os) :=
  Crypto.HMACKey.x86_64_scalar_equal os

example {os base} (c : ScalarInvocation os base) (i : Fin c.input.bytes.size) :
    (byteView c.state.mem).read64 (c.state.regs.get .rdi) = BitVec.ofNat 64 c.input.size ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    (byteView c.state.mem).read8 ((c.state.regs.get .rdi) + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.input.bytes.size < 2^61 :=
  ⟨c.caller.encoded.size, c.caller.encoded.offset, c.caller.encoded.count, c.caller.encoded.bytes i, c.caller.lengthBound⟩

example {os base} (c : ScalarInvocation os base) :
    ∃ out, ProfileSerialSteps false os base c.state out c.input c.extent c.authority ∧
      out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp) ∧ out.regs.get .rsp = c.state.regs.get .rsp + 8#64 ∧
      out.ms = none ∧ out.flags.df = false ∧ out.regs.get .rax = 0#64 ∧
      (∀ j : Fin 6, out.regs.get (savedReg j) = c.state.regs.get (savedReg j)) ∧
      (∀ j : Fin 64, out.mem.read (c.state.regs.get .rsi + BitVec.ofNat 64 j.val) =
        (EthLib.Cryptography.Hash.Hmac.blockKey c.input.bytes)[j.val]!.toBitVec) ∧
      (∀ p, ¬ (⟨c.state.regs.get .rsp - 568#64, 568⟩ : Region).Contains p →
        ¬ (⟨c.state.regs.get .rsi, 64⟩ : Region).Contains p → out.mem.read p = c.state.mem.read p) := by
  obtain ⟨out, run, sp, pc, live, direction, status, saved, bytes, frame⟩ := (Crypto.HMACKey.x86_64_scalar_equal os).referenceAndSafety.2 c
  refine ⟨out, run, pc, sp, live, direction.trans c.caller.direction, status, saved, ?_, frame⟩
  intro i
  rw [← Crypto.HMACKey.reference_byte c.input i]
  exact bytes i

example {os base} (c d : ScalarInvocation os base)
    (same : ScalarSamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD ∧ outC.rip = outD.rip :=
  (Crypto.HMACKey.x86_64_scalar_equal os).publicControlAndAddresses c d same envC envD tickC tickD

example {os base} (c : ScalarInvocation os base) :
    ∃ steps : Nat, ∀ (d : ScalarInvocation os base) (_ : ScalarSamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (Crypto.HMACKey.x86_64_scalar_equal os).instructionTiming.2 c

example {os base} (c : ScalarInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (run : c.Execution env tick out trace) :
    ∀ report ∈ trace.reports, CallAccess (profileKeyScope false os base c.state c.extent) report :=
  (Crypto.HMACKey.x86_64_scalar_equal os).permittedDisclosures c env tick run

example (os : System) : Stateless.Equal (Crypto.HMACKey.x86SHARequirements os) :=
  Crypto.HMACKey.x86_64_sha_equal os

example {os base} (c : AcceleratedInvocation os base) (i : Fin c.input.bytes.size) :
    (byteView c.state.mem).read64 (c.state.regs.get .rdi) = BitVec.ofNat 64 c.input.size ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    (byteView c.state.mem).read64 ((c.state.regs.get .rdi) + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    (byteView c.state.mem).read8 ((c.state.regs.get .rdi) + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.input.bytes.size < 2^61 :=
  ⟨c.caller.encoded.size, c.caller.encoded.offset, c.caller.encoded.count, c.caller.encoded.bytes i, c.caller.lengthBound⟩

example {os base} (c : AcceleratedInvocation os base) :
    ∃ out, ProfileSerialSteps true os base c.state out c.input c.extent c.authority ∧
      out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp) ∧ out.regs.get .rsp = c.state.regs.get .rsp + 8#64 ∧
      out.ms = none ∧ out.flags.df = false ∧ out.regs.get .rax = 0#64 ∧
      (∀ j : Fin 6, out.regs.get (savedReg j) = c.state.regs.get (savedReg j)) ∧
      (∀ j : Fin 64, out.mem.read (c.state.regs.get .rsi + BitVec.ofNat 64 j.val) =
        (EthLib.Cryptography.Hash.Hmac.blockKey c.input.bytes)[j.val]!.toBitVec) ∧
      (∀ p, ¬ (⟨c.state.regs.get .rsp - 200#64, 200⟩ : Region).Contains p →
        ¬ (⟨c.state.regs.get .rsi, 64⟩ : Region).Contains p → out.mem.read p = c.state.mem.read p) := by
  obtain ⟨out, run, sp, pc, live, direction, status, saved, bytes, frame⟩ := (Crypto.HMACKey.x86_64_sha_equal os).referenceAndSafety.2 c
  refine ⟨out, run, pc, sp, live, direction.trans c.caller.direction, status, saved, ?_, frame⟩
  intro i
  rw [← Crypto.HMACKey.reference_byte c.input i]
  exact bytes i

example {os base} (c d : AcceleratedInvocation os base)
    (same : AcceleratedSamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD trace, c.Execution envC tickC outC trace ∧ d.Execution envD tickD outD trace ∧
      c.Result outC ∧ d.Result outD ∧ outC.rip = outD.rip :=
  (Crypto.HMACKey.x86_64_sha_equal os).publicControlAndAddresses c d same envC envD tickC tickD

example {os base} (c : AcceleratedInvocation os base) :
    ∃ steps : Nat, ∀ (d : AcceleratedInvocation os base) (_ : AcceleratedSamePublic c d) (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = steps :=
  (Crypto.HMACKey.x86_64_sha_equal os).instructionTiming.2 c

example {os base} (c : AcceleratedInvocation os base) (env : c.Environment) (tick : Nat)
    {out trace} (run : c.Execution env tick out trace) :
    ∀ report ∈ trace.reports, CallAccess (profileKeyScope true os base c.state c.extent) report :=
  (Crypto.HMACKey.x86_64_sha_equal os).permittedDisclosures c env tick run

end Crypto.HMACSHA256.X86_64.hmac_key

namespace Crypto.HMACSHA256.RISCV64.hmac_key

open Crypto.RISCV64 Crypto.RISCV64.SailPort

example : Stateless.Equal narrowRequirements := Crypto.HMACKey.riscv64_equal

example {base} (c : KeySailInvocation base) (i : Fin c.input.bytes.size) :
    c.state.mem.read64 (c.state.reg 10#5) = BitVec.ofNat 64 c.input.size ∧
    c.state.mem.read64 (c.state.reg 10#5 + 8#64) = BitVec.ofNat 64 c.input.offset ∧
    c.state.mem.read64 (c.state.reg 10#5 + 16#64) = BitVec.ofNat 64 c.input.bytes.size ∧
    c.state.mem.read8 (c.state.reg 10#5 + BitVec.ofNat 64 (c.input.offset + i.val)) = c.input.bytes[i.val]!.toBitVec ∧
    c.input.bytes.size < 2^61 :=
  ⟨c.caller.encoded.size, c.caller.encoded.offset, c.caller.encoded.count,
    c.caller.encoded.bytes i, c.caller.lengthBound⟩

example {base} (c : KeySailInvocation base) :
    ∃ out machine trace, c.Execution (keySerialEnvironment c) 0 out machine trace ∧
      out.pc = c.state.reg 1#5 ∧ out.reg 2#5 = c.state.reg 2#5 ∧ out.reg 10#5 = 0#64 ∧
      (∀ r : Fin 13, out.reg (frameSlot r.val).register = c.state.reg (frameSlot r.val).register) ∧
      out.reg 3#5 = c.state.reg 3#5 ∧ out.reg 4#5 = c.state.reg 4#5 ∧
      StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧
      (∀ j : Fin 64, out.mem.read8 (c.state.reg 11#5 + BitVec.ofNat 64 j.val) =
        (EthLib.Cryptography.Hash.Hmac.blockKey c.input.bytes)[j.val]!.toBitVec) ∧
      (∀ p, ¬ (⟨c.state.reg 2#5 - 592#64, 592⟩ : Region).Contains p →
        ¬ (⟨c.state.reg 11#5, 64⟩ : Region).Contains p → out.mem.cells p = c.state.mem.cells p) := by
  obtain ⟨out, machine, trace, run, result, _, frame⟩ := Crypto.HMACKey.riscv64_equal.referenceAndSafety c
  refine ⟨out, machine, trace, run, result.1.returnPC, result.1.stack, result.1.status, result.1.saved,
    result.1.pointers _ (.inl rfl), result.1.pointers _ (.inr rfl), result.2.1, result.2.2, ?_, frame⟩
  intro i
  rw [← Crypto.HMACKey.reference_byte c.input i]
  exact result.1.bytes i

example {base} (c d : KeySailInvocation base)
    (same : KeySailSamePublic c d) (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ outC outD finalC finalD trace, c.Execution envC tickC outC finalC trace ∧
      d.Execution envD tickD outD finalD trace ∧ c.Result outC finalC ∧ d.Result outD finalD ∧ outC.pc = outD.pc :=
  Crypto.HMACKey.riscv64_equal.publicControlAndAddresses c d same envC envD tickC tickD

example {base} (c : KeySailInvocation base) :
    ∃ steps : Nat, steps ≤ (if c.input.bytes.size ≤ 64 then 50 + 8 * (c.input.bytes.size / 8) +
        7 * (c.input.bytes.size % 8) else 45 + callSteps c.input.bytes.size) ∧
      ∀ (d : KeySailInvocation base) (_ : KeySailSamePublic c d) (env : d.Environment) (tick : Nat),
        ∃ out machine trace, d.Execution env tick out machine trace ∧ trace.length = steps :=
  Crypto.HMACKey.riscv64_equal.instructionTiming.2 c

end Crypto.HMACSHA256.RISCV64.hmac_key
