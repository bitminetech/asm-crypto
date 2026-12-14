import Proofs.HKDFSHA256.ExpandAllEqual

namespace Crypto.HKDFSHA256.RISCV64.hkdf_expand

open Crypto.Baseline Crypto.Reference Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.HMACSHA256
open Crypto.HMACSHA256.RISCV64 (LinkedSailRun routineAddress PreservesPointers frameSlot)

example {base} (c : Invocation base) :
    c.call.buffers.prk.base = c.call.state.reg 10 ∧
    c.call.buffers.info.base = c.call.state.reg 11 ∧
    c.call.buffers.length = c.call.state.reg 12 ∧
    c.call.buffers.scratch.base = c.call.state.reg 13 ∧
    c.call.buffers.output.base = c.call.state.reg 14 :=
  ⟨congrArg (·.prk.base) c.call.caller.buffers,
    congrArg (·.info.base) c.call.caller.buffers,
    congrArg ExpandBuffers.length c.call.caller.buffers,
    congrArg (·.scratch.base) c.call.caller.buffers,
    congrArg (·.output.base) c.call.caller.buffers⟩

example : Stateless.Equal scheduledRequirements := Crypto.HKDFExpand.riscv64_equal

example {base} (c : Invocation base) (i : Fin c.call.prk.bytes.size) (j : Fin c.call.info.bytes.size) :
    c.call.state.mem.read64 c.call.buffers.prk.base = BitVec.ofNat 64 c.call.prk.size ∧
    c.call.state.mem.read64 (c.call.buffers.prk.base + 8#64) = BitVec.ofNat 64 c.call.prk.offset ∧
    c.call.state.mem.read64 (c.call.buffers.prk.base + 16#64) = BitVec.ofNat 64 c.call.prk.bytes.size ∧
    c.call.state.mem.read8 (c.call.buffers.prk.base + BitVec.ofNat 64 (c.call.prk.offset + i.val)) = c.call.prk.bytes[i.val]!.toBitVec ∧
    c.call.state.mem.read64 c.call.buffers.info.base = BitVec.ofNat 64 c.call.info.size ∧
    c.call.state.mem.read64 (c.call.buffers.info.base + 8#64) = BitVec.ofNat 64 c.call.info.offset ∧
    c.call.state.mem.read64 (c.call.buffers.info.base + 16#64) = BitVec.ofNat 64 c.call.info.bytes.size ∧
    c.call.state.mem.read8 (c.call.buffers.info.base + BitVec.ofNat 64 (c.call.info.offset + j.val)) = c.call.info.bytes[j.val]!.toBitVec ∧
    c.call.prk.size ≤ c.call.buffers.prk.bytes ∧ c.call.info.size ≤ c.call.buffers.info.bytes ∧
    c.call.prk.bytes.size < 2^61 ∧ c.call.info.bytes.size < 2^61 - 97 ∧
    c.call.state.mem.read64 c.call.buffers.length = BitVec.ofNat 64 c.call.length ∧
    c.call.state.mem.read64 c.call.buffers.scratch.base = BitVec.ofNat 64 c.call.buffers.scratch.bytes ∧
    c.call.state.mem.read64 c.call.buffers.output.base = BitVec.ofNat 64 c.call.buffers.output.bytes := by
  let d := c.call.caller.data
  exact ⟨d.prkBytes.size, d.prkBytes.offset, d.prkBytes.count, d.prkBytes.bytes i,
    d.infoBytes.size, d.infoBytes.offset, d.infoBytes.count, d.infoBytes.bytes j,
    d.prkFits, d.infoFits, d.prkLength, d.infoLength, d.lengthBytes, d.scratchBytes, d.outputBytes⟩

example {base} (c d : Invocation base) (same : c.call.Public d.call)
    (envC : Environment c) (envD : Environment d) (tickC tickD : Nat) :
    ∃ outC outD mC mD trace,
      LinkedSailRun base envC.schedule tickC c.machine c.call.state trace mC outC ∧
      LinkedSailRun base envD.schedule tickD d.machine d.call.state trace mD outD ∧
      c.Result outC mC ∧ d.Result outD mD ∧ outC.pc = outD.pc ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size := by
  obtain ⟨a, b, m, n, trace, h, k, r, s, pc, bound⟩ := scheduled_pair c d same envC envD tickC tickD
  exact ⟨a, b, m, n, trace, h.1, k.1, r, s, pc, bound⟩

example {base} (c : Invocation base) (env : Environment c) (tick : Nat) :
    ∃ out machine trace, c.Execution env tick out machine trace ∧
      trace.getLast? = some [.fetch (routineAddress base expand + 0x1e8#64) 2] ∧
      out.reg 10 = BitVec.ofNat 64
        (if 8160 < c.call.length then 2 else if c.call.buffers.scratch.bytes < 129 + c.call.info.bytes.size ∨
          c.call.buffers.output.bytes < 24 + c.call.length then 1 else 0) ∧
      out.reg 2 = c.call.state.reg 2 ∧ out.pc = c.call.state.reg 1 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.call.state.reg (frameSlot i.val).register) ∧
      PreservesPointers c.call.state out ∧ StateAgrees machine out ∧ SystemRegistersAgree c.machine machine ∧
      (expandStatus c.call.buffers c.call.prk c.call.info c.call.length = 0 →
        EncodedByteList out.mem c.call.buffers.output.base
          ⟨c.call.buffers.output.bytes, 24, hkdfExpandBytes c.call.prk.bytes c.call.info.bytes c.call.length⟩ ∧
        out.mem.read64 (c.call.buffers.scratch.base + 8#64) = BitVec.ofNat 64 (c.call.buffers.scratch.bytes - 8) ∧
        (∀ i : Fin c.call.info.bytes.size, out.mem.read8 (c.call.buffers.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
          c.call.info.bytes[i.val]!.toBitVec) ∧
        (∀ k, hkdfBlockCount c.call.length = k + 1 →
          EncodedByteList out.mem (c.call.buffers.scratch.base + 8#64)
            (hkdfBlockInner c.call.prk c.call.info k c.call.buffers.scratch.bytes))) ∧
      (expandStatus c.call.buffers c.call.prk c.call.info c.call.length ≠ 0 →
        ∀ p, c.call.scope.protected p → ¬ (savedFrame c.call.state).Contains p →
          out.mem.cells p = c.call.state.mem.cells p) ∧
      (∀ p, c.call.scope.protected p → ¬ c.call.buffers.stack.Contains p →
        ¬ (expandScratchWritten c.call.buffers c.call.info).Contains p →
        ¬ (expandOutputWritten c.call.buffers c.call.length).Contains p →
        out.mem.cells p = c.call.state.mem.cells p) ∧
      (c.call.length = 0 → expandStatus c.call.buffers c.call.prk c.call.info c.call.length = 0 →
        ∀ p, c.call.scope.protected p → ¬ c.call.buffers.stack.Contains p →
          ¬ (Crypto.HMACSHA256.regionSlice c.call.buffers.scratch 8 8).Contains p →
          ¬ (Crypto.HMACSHA256.regionSlice c.call.buffers.scratch 128 c.call.info.bytes.size).Contains p →
          ¬ (expandOutputWritten c.call.buffers c.call.length).Contains p →
          out.mem.cells p = c.call.state.mem.cells p) ∧
      trace.length ≤ expandStepBound c.call.prk.bytes.size c.call.info.bytes.size := by
  obtain ⟨out, machine, trace, run, r, bound⟩ := scheduled c env tick
  exact ⟨out, machine, trace, run, run.2.2.2,
    r.1.status.trans (congrArg (BitVec.ofNat 64) (hkdfExpand_status_priority _ _ _ _ _)),
    r.1.sp, r.1.pc, r.1.saved, r.1.platform, r.2.1, r.2.2,
    fun ok => ⟨r.1.success ok, r.1.scratchSize ok, r.1.scratchInfo ok, r.1.scratchInner ok⟩, r.1.failure, r.1.frame, r.1.zeroFrame, bound⟩

end Crypto.HKDFSHA256.RISCV64.hkdf_expand
