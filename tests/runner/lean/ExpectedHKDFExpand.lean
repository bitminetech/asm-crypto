import Proofs.HKDFSHA256.ExpandAllEqual

open Crypto.Baseline Crypto.Reference Crypto.HMACSHA256
open Crypto.HMACSHA256.KeyProfile (System)
open EthLib.Cryptography.Hash

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

example (prk info : ByteArray) (length : Nat) :
    (32 ≤ prk.size → hkdfExpandKey prk = prk) ∧
    (32 ≤ prk.size → length ≤ 8160 → Hkdf.expand prk info length = .ok (hkdfExpandBytes prk info length)) ∧
    (prk.size < 32 → Hkdf.expand prk info length = .error (.keyTooShort prk.size)) ∧
    (length ≤ 8160 → Hkdf.expand (hkdfExpandKey prk) info length = .ok (hkdfExpandBytes prk info length)) ∧
    (8160 < length → Hkdf.expand (hkdfExpandKey prk) info length = .error (.outputTooLong length)) :=
  ⟨hkdfExpandKey_unchanged prk, hkdfExpand_ethlib_raw prk info length,
    hkdfExpand_ethlib_short prk info length, hkdfExpand_ethlib_admitted prk info length,
    hkdfExpand_ethlib_length prk info length⟩

example (prk info : ByteList) (length scratch output : Nat) :
    (hkdfExpand prk info length scratch output).status =
      if 8160 < length then 2
      else if scratch < 129 + info.bytes.size ∨ output < 24 + length then 1 else 0 :=
  hkdfExpand_status_priority prk info length scratch output

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.HMACSHA256.ARM64

example {fast os base} (c : ProfileInvocation fast os base) :
    c.buffers.prk.base = c.state.cpu.readReg64 .x0 ∧
    c.buffers.info.base = c.state.cpu.readReg64 .x1 ∧
    c.buffers.length = c.state.cpu.readReg64 .x2 ∧
    c.buffers.scratch.base = c.state.cpu.readReg64 .x3 ∧
    c.buffers.output.base = c.state.cpu.readReg64 .x4 :=
  ⟨congrArg (·.prk.base) c.caller.buffers,
    congrArg (·.info.base) c.caller.buffers,
    congrArg ExpandBuffers.length c.caller.buffers,
    congrArg (·.scratch.base) c.caller.buffers,
    congrArg (·.output.base) c.caller.buffers⟩

example (os : System) : Stateless.Equal (profileRequirements false os) := Crypto.HKDFExpand.arm64_scalar_equal os
example (os : System) : Stateless.Equal (profileRequirements true os) := Crypto.HKDFExpand.arm64_sha_equal os

example {fast os base} (c : ProfileInvocation fast os base) (i : Fin c.prk.bytes.size) (j : Fin c.info.bytes.size) :
    c.state.cpu.mem.read64 c.buffers.prk.base = BitVec.ofNat 64 c.prk.size ∧
    c.state.cpu.mem.read64 (c.buffers.prk.base + 8#64) = BitVec.ofNat 64 c.prk.offset ∧
    c.state.cpu.mem.read64 (c.buffers.prk.base + 16#64) = BitVec.ofNat 64 c.prk.bytes.size ∧
    c.state.cpu.mem.read8 (c.buffers.prk.base + BitVec.ofNat 64 (c.prk.offset + i.val)) = c.prk.bytes[i.val]!.toBitVec ∧
    c.state.cpu.mem.read64 c.buffers.info.base = BitVec.ofNat 64 c.info.size ∧
    c.state.cpu.mem.read64 (c.buffers.info.base + 8#64) = BitVec.ofNat 64 c.info.offset ∧
    c.state.cpu.mem.read64 (c.buffers.info.base + 16#64) = BitVec.ofNat 64 c.info.bytes.size ∧
    c.state.cpu.mem.read8 (c.buffers.info.base + BitVec.ofNat 64 (c.info.offset + j.val)) = c.info.bytes[j.val]!.toBitVec ∧
    c.prk.size ≤ c.buffers.prk.bytes ∧ c.info.size ≤ c.buffers.info.bytes ∧
    c.prk.bytes.size < 2^61 ∧ c.info.bytes.size < 2^61 - 97 ∧
    c.state.cpu.mem.read64 c.buffers.length = BitVec.ofNat 64 c.length ∧
    c.state.cpu.mem.read64 c.buffers.scratch.base = BitVec.ofNat 64 c.buffers.scratch.bytes ∧
    c.state.cpu.mem.read64 c.buffers.output.base = BitVec.ofNat 64 c.buffers.output.bytes := by
  let d := c.caller.data
  exact ⟨d.prkBytes.size, d.prkBytes.offset, d.prkBytes.count, d.prkBytes.bytes i,
    d.infoBytes.size, d.infoBytes.offset, d.infoBytes.count, d.infoBytes.bytes j,
    d.prkFits, d.infoFits, d.prkLength, d.infoLength, d.lengthBytes, d.scratchBytes, d.outputBytes⟩

example {fast os base} (c : ProfileInvocation fast os base) :
    (if fast then 544 else 832) ≤ c.state.cpu.sp.toNat ∧ (c.buffers.prk.base).toNat % 8 = 0 ∧
    (c.buffers.info.base).toNat % 8 = 0 ∧ c.buffers.length.toNat % 8 = 0 ∧
    (c.buffers.scratch.base).toNat % 8 = 0 ∧ (c.buffers.output.base).toNat % 8 = 0 := by
  refine ⟨?_, c.caller.prkAligned, c.caller.infoAligned, c.caller.lengthAligned, c.caller.scratchAligned, c.caller.outputAligned⟩
  cases fast <;> exact c.caller.available

example {fast os base} (c d : ProfileInvocation fast os base) (same : c.Public d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, ExpandScheduled fast os base envC tickC c.state.cpu trace a.cpu ∧
      ExpandScheduled fast os base envD tickD d.state.cpu trace b.cpu ∧
      c.Outcome a ∧ d.Outcome b ∧ a.cpu.pc = b.cpu.pc :=
  by
    obtain ⟨a, b, trace, h, k, r, s, pc⟩ := (profile_expand_equal fast os).publicControlAndAddresses c d same envC envD tickC tickD
    exact ⟨a, b, trace, h.1, k.1, r, s, pc⟩

example {fast os base} (c : ProfileInvocation fast os base) :
    ∃ n, ∀ (d : ProfileInvocation fast os base), c.Public d → ∀ (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = n :=
  (profile_expand_equal fast os).instructionTiming.2 c

example {fast os base} (c : ProfileInvocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧
      trace.getLast? = some ⟨routineAddress base expand + 0x1fc#64, c.state.cpu.readReg64 .lr,
        c.state.cpu.sp, c.state.cpu.sp, []⟩ ∧
      out.cpu.readReg64 .x0 = BitVec.ofNat 64
        (if 8160 < c.length then 2 else if c.buffers.scratch.bytes < 129 + c.info.bytes.size ∨
          c.buffers.output.bytes < 24 + c.length then 1 else 0) ∧
      out.cpu.sp = c.state.cpu.sp ∧ out.cpu.pc = c.state.cpu.readReg64 .lr ∧ out.fpcr = c.state.fpcr ∧
      FinishPlatform c.state.cpu out.cpu ∧
      (∀ k : Fin 12, out.cpu.readReg64 (savedRegister k.val) = c.state.cpu.readReg64 (savedRegister k.val)) ∧
      (c.status ≠ 0 → ∀ p, c.scope.protected p → ¬ (savedFrame c.state.cpu).Contains p →
        out.cpu.mem.cells p = c.state.cpu.mem.cells p) ∧
      (c.status = 0 →
        EncodedByteList out.cpu.mem c.buffers.output.base
          ⟨c.buffers.output.bytes, 24, hkdfExpandBytes c.prk.bytes c.info.bytes c.length⟩) ∧
      (∀ p, c.scope.protected p → ¬ c.buffers.stack.Contains p →
        ¬ (expandScratchWritten c.buffers c.info).Contains p → ¬ (expandOutputWritten c.buffers c.length).Contains p →
        out.cpu.mem.cells p = c.state.cpu.mem.cells p) ∧
      (c.status = 0 →
        out.cpu.mem.read64 (c.buffers.scratch.base + 8#64) = BitVec.ofNat 64 (c.buffers.scratch.bytes - 8) ∧
        (∀ i : Fin c.info.bytes.size,
          out.cpu.mem.read8 (c.buffers.scratch.base + 128#64 + BitVec.ofNat 64 i.val) = c.info.bytes[i.val]!.toBitVec) ∧
        (∀ k, hkdfBlockCount c.length = k + 1 →
          EncodedByteList out.cpu.mem (c.buffers.scratch.base + 8#64)
            (hkdfBlockInner c.prk c.info k c.buffers.scratch.bytes))) ∧
      (c.length = 0 → c.status = 0 →
        ∀ p, c.scope.protected p → ¬ c.buffers.stack.Contains p →
          ¬ (Crypto.HMACSHA256.regionSlice c.buffers.scratch 8 8).Contains p →
          ¬ (Crypto.HMACSHA256.regionSlice c.buffers.scratch 128 c.info.bytes.size).Contains p →
          ¬ (expandOutputWritten c.buffers c.length).Contains p →
          out.cpu.mem.cells p = c.state.cpu.mem.cells p) := by
  obtain ⟨out, trace, ran, result⟩ := (profile_expand_equal fast os).concurrentExecution c env tick
  have last := ran.2.2.last_return
  have stack : localStack c.state.cpu + 192#64 = c.state.cpu.sp := BitVec.sub_add_cancel _ _
  have ret := last.trans (show
    (frameReturnEvents (routineAddress base expand + 0x1e4#64) (localStack c.state.cpu) 192#64
      (c.state.cpu.readReg64 .lr)).getLast? = _ by
        simp only [frameReturnEvents, stack, BitVec.add_assoc]
        rfl)
  exact ⟨out, trace, ran, ret,
    result.1.status.trans (congrArg (BitVec.ofNat 64) (hkdfExpand_status_priority _ _ _ _ _)),
    result.1.sp, result.1.pc, result.2.1, result.2.2, result.1.saved,
    result.1.failure, result.1.success, result.1.frame,
    fun ok => ⟨result.1.scratchSize ok, result.1.scratchInfo ok, result.1.scratchInner ok⟩,
    result.1.zeroFrame⟩

end Crypto.HKDFSHA256.ARM64

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.HMACSHA256.X86_64

example {fast os base} (c : ProfileInvocation fast os base) :
    c.buffers.prk.base = c.state.regs.get .rdi ∧
    c.buffers.info.base = c.state.regs.get .rsi ∧
    c.buffers.length = c.state.regs.get .rdx ∧
    c.buffers.scratch.base = c.state.regs.get .rcx ∧
    c.buffers.output.base = c.state.regs.get .r8 :=
  ⟨congrArg (·.prk.base) c.caller.buffers,
    congrArg (·.info.base) c.caller.buffers,
    congrArg ExpandBuffers.length c.caller.buffers,
    congrArg (·.scratch.base) c.caller.buffers,
    congrArg (·.output.base) c.caller.buffers⟩

example (os : System) : Stateless.Equal (profileRequirements false os) := Crypto.HKDFExpand.x86_64_scalar_equal os
example (os : System) : Stateless.Equal (profileRequirements true os) := Crypto.HKDFExpand.x86_64_sha_equal os

example {fast os base} (c : ProfileInvocation fast os base) (i : Fin c.prk.bytes.size) (j : Fin c.info.bytes.size) :
    c.state.mem.readSize .q c.buffers.prk.base = BitVec.ofNat 64 c.prk.size ∧
    c.state.mem.readSize .q (c.buffers.prk.base + 8#64) = BitVec.ofNat 64 c.prk.offset ∧
    c.state.mem.readSize .q (c.buffers.prk.base + 16#64) = BitVec.ofNat 64 c.prk.bytes.size ∧
    c.state.mem.read (c.buffers.prk.base + BitVec.ofNat 64 (c.prk.offset + i.val)) = c.prk.bytes[i.val]!.toBitVec ∧
    c.state.mem.readSize .q c.buffers.info.base = BitVec.ofNat 64 c.info.size ∧
    c.state.mem.readSize .q (c.buffers.info.base + 8#64) = BitVec.ofNat 64 c.info.offset ∧
    c.state.mem.readSize .q (c.buffers.info.base + 16#64) = BitVec.ofNat 64 c.info.bytes.size ∧
    c.state.mem.read (c.buffers.info.base + BitVec.ofNat 64 (c.info.offset + j.val)) = c.info.bytes[j.val]!.toBitVec ∧
    c.prk.size ≤ c.buffers.prk.bytes ∧ c.info.size ≤ c.buffers.info.bytes ∧
    c.prk.bytes.size < 2^61 ∧ c.info.bytes.size < 2^61 - 97 ∧
    c.state.mem.readSize .q c.buffers.length = BitVec.ofNat 64 c.length ∧
    c.state.mem.readSize .q c.buffers.scratch.base = BitVec.ofNat 64 c.buffers.scratch.bytes ∧
    c.state.mem.readSize .q c.buffers.output.base = BitVec.ofNat 64 c.buffers.output.bytes := by
  let d := c.caller.data
  exact ⟨(byteView_read64 _ _).trans d.prkBytes.size,
    (byteView_read64 _ _).trans d.prkBytes.offset, (byteView_read64 _ _).trans d.prkBytes.count,
    (byteView_read _ _).symm.trans (d.prkBytes.bytes i), (byteView_read64 _ _).trans d.infoBytes.size,
    (byteView_read64 _ _).trans d.infoBytes.offset, (byteView_read64 _ _).trans d.infoBytes.count,
    (byteView_read _ _).symm.trans (d.infoBytes.bytes j), d.prkFits, d.infoFits, d.prkLength, d.infoLength,
    (byteView_read64 _ _).trans d.lengthBytes, (byteView_read64 _ _).trans d.scratchBytes,
    (byteView_read64 _ _).trans d.outputBytes⟩

example {fast os base} (c : ProfileInvocation fast os base) :
    c.buffers.stack.bytes = (if fast then 496 else 864) ∧ c.buffers.prk.base.toNat % 8 = 0 ∧
    c.buffers.info.base.toNat % 8 = 0 ∧ c.buffers.length.toNat % 8 = 0 ∧
    c.buffers.scratch.base.toNat % 8 = 0 ∧ c.buffers.output.base.toNat % 8 = 0 := by
  refine ⟨?_, c.caller.prkAligned, c.caller.infoAligned, c.caller.lengthAligned, c.caller.scratchAligned, c.caller.outputAligned⟩
  cases fast <;> exact c.caller.localMemory.stack_bytes

example {fast os base} (c d : ProfileInvocation fast os base) (same : c.Public d)
    (envC : c.Environment) (envD : d.Environment) (tickC tickD : Nat) :
    ∃ a b trace, ExpandProfileScheduled fast os base c.authority c.state c.buffers envC tickC c.state trace a ∧
      ExpandProfileScheduled fast os base d.authority d.state d.buffers envD tickD d.state trace b ∧
      c.Outcome a ∧ d.Outcome b ∧ a.rip = b.rip :=
  by
    obtain ⟨a, b, trace, h, k, r, s, pc⟩ := (profile_expand_equal fast os).publicControlAndAddresses c d same envC envD tickC tickD
    exact ⟨a, b, trace, h.1, k.1, r, s, pc⟩

example {fast os base} (c : ProfileInvocation fast os base) :
    ∃ n, ∀ (d : ProfileInvocation fast os base), c.Public d → ∀ (env : d.Environment) (tick : Nat),
      ∃ out trace, d.Execution env tick out trace ∧ trace.length = n :=
  (profile_expand_equal fast os).instructionTiming.2 c

example {fast os base} (c : ProfileInvocation fast os base) (env : c.Environment) (tick : Nat) :
    ∃ out trace, c.Execution env tick out trace ∧
      trace.getLast? = some (routineAddress base expand + 0x1de#64, ⟨.ret, 1⟩,
        [⟨false, c.state.regs.get .rsp, 8⟩]) ∧
      out.regs.get .rax = BitVec.ofNat 64
        (if 8160 < c.length then 2 else if c.buffers.scratch.bytes < 129 + c.info.bytes.size ∨
          c.buffers.output.bytes < 24 + c.length then 1 else 0) ∧
      out.regs.get .rsp = c.state.regs.get .rsp + 8#64 ∧
      out.rip = c.state.mem.readSize .q (c.state.regs.get .rsp) ∧
      FinishSHAPlatform out = FinishSHAPlatform c.state ∧
      (∀ k : Fin 6, out.regs.get (savedReg k) = c.state.regs.get (savedReg k)) ∧
      (c.status ≠ 0 → ∀ p, c.scope.protected p → ¬ (savedFrame c.state).Contains p →
        out.mem.read p = c.state.mem.read p) ∧
      (c.status = 0 →
        EncodedByteList (byteView out.mem) c.buffers.output.base
          ⟨c.buffers.output.bytes, 24, hkdfExpandBytes c.prk.bytes c.info.bytes c.length⟩) ∧
      (∀ p, c.scope.protected p → ¬ c.buffers.stack.Contains p →
        ¬ (expandScratchWritten c.buffers c.info).Contains p → ¬ (expandOutputWritten c.buffers c.length).Contains p →
        out.mem.read p = c.state.mem.read p) ∧
      (c.status = 0 →
        out.mem.readSize .q (c.buffers.scratch.base + 8#64) = BitVec.ofNat 64 (c.buffers.scratch.bytes - 8) ∧
        (∀ i : Fin c.info.bytes.size,
          out.mem.read (c.buffers.scratch.base + 128#64 + BitVec.ofNat 64 i.val) = c.info.bytes[i.val]!.toBitVec) ∧
        (∀ k, hkdfBlockCount c.length = k + 1 →
          EncodedByteList (byteView out.mem) (c.buffers.scratch.base + 8#64)
            (hkdfBlockInner c.prk c.info k c.buffers.scratch.bytes))) ∧
      (c.length = 0 → c.status = 0 →
        ∀ p, c.scope.protected p → ¬ c.buffers.stack.Contains p →
          ¬ (Crypto.HMACSHA256.regionSlice c.buffers.scratch 8 8).Contains p →
          ¬ (Crypto.HMACSHA256.regionSlice c.buffers.scratch 128 c.info.bytes.size).Contains p →
          ¬ (expandOutputWritten c.buffers c.length).Contains p →
          out.mem.read p = c.state.mem.read p) := by
  obtain ⟨out, trace, ran, result⟩ := (profile_expand_equal fast os).concurrentExecution c env tick
  have last := ran.2.2.last_return
  simp only [frameReturnEvents, restoreEvents, returnSlots, List.getLast?_cons_cons, List.getLast?_singleton,
    HmacRoutine.allocLength, HmacRoutine.locals, localStack, BitVec.add_assoc] at last
  have sp : c.state.regs.get .rsp - 152#64 + (104#64 + (8#64 + (8#64 + (8#64 + (8#64 + (8#64 + 8#64)))))) =
    c.state.regs.get .rsp := BitVec.sub_add_cancel _ 152#64
  refine ⟨out, trace, ran, ?_, result.1.status.trans (congrArg (BitVec.ofNat 64) (hkdfExpand_status_priority _ _ _ _ _)),
    result.1.sp, result.1.pc, result.2, result.1.saved, result.1.failure, result.1.success, result.1.frame,
    fun ok => ⟨result.1.scratchSize ok, result.1.scratchInfo ok, result.1.scratchInner ok⟩,
    result.1.zeroFrame⟩
  rw [sp] at last
  exact last

end Crypto.HKDFSHA256.X86_64
