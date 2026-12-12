import Proofs.Ed25519Hash.RISCV64Public

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.SHA512Update.RISCV64 (CallerMemory PublicEntry fill oldCount updateScope)
open Crypto.SHA512Block.RISCV64 (seedUpdateInput)
open Crypto.SHA512Update.ARM64 (readInput)
open Crypto.SHA512Final.RISCV64 (final_serial_matched)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (count_exact)

private theorem updatePublic {base : Addr} {s t : CPU} {m n : ByteList} {se te : Nat}
    (ls : CallerMemory base s m se) (lt : CallerMemory base t n te)
    (sp : s.reg 2#5 = t.reg 2#5) (ctx : s.reg 10#5 = t.reg 10#5)
    (descriptor : s.reg 11#5 = t.reg 11#5) (link : s.reg 1#5 = t.reg 1#5)
    (offset : m.offset = n.offset) (length : m.bytes.size = n.bytes.size)
    (prior : (readInput s.mem (s.reg 10#5)).count = (readInput t.mem (t.reg 10#5)).count) :
    PublicEntry s t := by
  refine ⟨sp, ctx, descriptor, ?_, ?_, ?_, link⟩
  · rw [ls.payload_source, lt.payload_source, descriptor, offset]
  · exact BitVec.eq_of_toNat_eq (ls.payload_count.trans (length.trans lt.payload_count.symm))
  · exact congrArg (· &&& 127#64) prior

private theorem prefixPublic {base : Addr} {s t : StreamingCall base} (h : PublicCall s t)
    (rs : PrefixReady s) (rt : PrefixReady t) :
    PublicEntry (updateView (updateBase base) (prefixEntry s) 88)
      (updateView (updateBase base) (prefixEntry t) 88) := by
  apply updatePublic rs.resources.admit rt.resources.admit
  · exact rs.sp.trans (h.frame.trans rt.sp.symm)
  · exact rs.context.trans (h.frame.trans rt.context.symm)
  · exact rs.descriptor.trans ((congrArg (· + 208#64) h.frame).trans rt.descriptor.symm)
  · exact rs.link.trans rt.link.symm
  · rfl
  · exact h.width
  · rw [updateView_input, updateView_input, rs.initial, rt.initial]

theorem PublicCall.prefixed {base : Addr} {s t : StreamingCall base} (h : PublicCall s t) :
    s.prefixed.count = t.prefixed.count :=
  BitVec.eq_of_toNat_eq (s.prefixedCount.trans (h.width.trans t.prefixedCount.symm))

theorem StreamingCall.fullCount {base : Addr} (s : StreamingCall base) :
    s.fullInput.count.toNat = s.prefixBytes.size + s.message.bytes.size :=
  (count_exact s.prefixed s.message.bytes.data s.payloadFits).trans
    (congrArg (· + s.message.bytes.size) s.prefixedCount)

theorem PublicCall.fullCount {base : Addr} {s t : StreamingCall base} (h : PublicCall s t) :
    s.fullInput.count = t.fullInput.count := by
  apply BitVec.eq_of_toNat_eq
  rw [s.fullCount, t.fullCount, h.width, h.count]

private theorem messagePublic {base : Addr} {s t : StreamingCall base} {x y : CPU} {events}
    (h : PublicCall s t) (rs : MessageReady s x events) (rt : MessageReady t y events) :
    PublicEntry (updateView (updateBase base) (messageEntry x) s.extent)
      (updateView (updateBase base) (messageEntry y) t.extent) := by
  apply updatePublic rs.resources.admit rt.resources.admit
  · exact rs.sp.trans (h.frame.trans rt.sp.symm)
  · exact rs.context.trans (h.frame.trans rt.context.symm)
  · exact rs.descriptor.trans (h.message.trans rt.descriptor.symm)
  · exact rs.link.trans rt.link.symm
  · exact h.offset
  · exact h.count
  · rw [updateView_input, updateView_input, rs.prefixed, rt.prefixed]
    exact h.prefixed

theorem throughUpdates_matched {base : Addr} {s t : StreamingCall base} (h : PublicCall s t)
    (rightsS : ScopedPermissions s.scope s.cpu.mem) (rightsT : ScopedPermissions t.scope t.cpu.mem) :
    ∃ events x y, Streamed s x events ∧ Streamed t y events := by
  obtain ⟨ps⟩ := prefixReady s rightsS
  obtain ⟨pt⟩ := prefixReady t rightsT
  obtain ⟨prefixTrace, firstS, firstT, prefixS, prefixT, valueS, valueT, frameS, frameT⟩ :=
    updateChild_matched ps.resources.admit pt.resources.admit (prefixPublic h ps pt)
      ps.subset pt.subset ps.fits pt.fits
  obtain ⟨ms⟩ := messageReady s ps rightsS prefixS valueS frameS
  obtain ⟨mt⟩ := messageReady t pt rightsT prefixT valueT frameT
  have same : ms.events = mt.events := by
    rw [ms.observed, mt.observed, prefix_observed h rightsS rightsT,
      handoff_observed .message ((valueS.abi.pc.trans ps.link).trans (valueT.abi.pc.trans pt.link).symm)]
  obtain ⟨messageTrace, outS, outT, pathS, pathT, valueS, valueT, frameS, frameT⟩ :=
    updateChild_matched ms.resources.admit mt.resources.admit (messagePublic h ms mt)
      ms.subset mt.subset ms.fits mt.fits
  refine ⟨ms.events ++ messageTrace, outS, outT,
    finishStreaming ms pathS valueS frameS, ?_⟩
  rw [same]
  exact finishStreaming mt pathT valueT frameT

private theorem finalPublic {base : Addr} {s t : ClosingCall base} {x y : CPU} {events}
    (h : PublicCall s.toStreamingCall t.toStreamingCall)
    (ls : FinalReady s x events) (lt : FinalReady t y events) :
    Crypto.SHA512Final.RISCV64.PublicEntry
      (finalView base (finalArg x)) (finalView base (finalArg y)) s.fullInput t.fullInput :=
  ⟨h.fullCount, ls.sp.trans (h.frame.trans lt.sp.symm), ls.ctx.trans (h.frame.trans lt.ctx.symm),
    ls.output.trans (h.output.trans lt.output.symm), ls.link.trans lt.link.symm⟩

theorem finished_matched {base : Addr} {s t : ClosingCall base}
    (h : PublicCall s.toStreamingCall t.toStreamingCall)
    (rightsS : ScopedPermissions s.scope s.cpu.mem) (rightsT : ScopedPermissions t.scope t.cpu.mem) :
    ∃ events x y, Finished s x events ∧ Finished t y events := by
  obtain ⟨_, startS, startT, streamS, streamT⟩ := throughUpdates_matched h rightsS rightsT
  obtain ⟨ls⟩ := finalReady s streamS rightsS
  obtain ⟨lt⟩ := finalReady t streamT rightsT
  have common : ls.events = lt.events := by
    rw [ls.observed, lt.observed, handoff_observed .final (streamS.pc.trans streamT.pc.symm)]
  obtain ⟨last, pathS, pathT, valueS, valueT⟩ := final_serial_matched
    ls.admit lt.admit ls.rights lt.rights (finalPublic h ls lt)
    ls.chain lt.chain ls.tail lt.tail ls.even lt.even
  obtain ⟨outS, rS⟩ := ls.compose pathS valueS
  obtain ⟨outT, rT⟩ := lt.compose pathT valueT
  have leaving := return_observed (rS.pc.trans rT.pc.symm) (rS.sp.trans (h.frame.trans rT.sp.symm))
  refine ⟨_, returned outS, returned outT, rS.close rightsS, ?_⟩
  rw [common, leaving]
  exact rT.close rightsT

end Crypto.Ed25519.Hash.RISCV64
