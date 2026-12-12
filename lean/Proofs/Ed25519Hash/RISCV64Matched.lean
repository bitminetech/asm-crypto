import Proofs.Ed25519Hash.RISCV64Public
import Proofs.Ed25519Hash.RISCV64RegisterFrame

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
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

private theorem copiedEventLength (s : CPU) (words : Nat) :
    (copyEvents s words).length = 6 * words := by
  induction words with
  | zero => rfl
  | succ n ih =>
    rw [copyEvents, List.length_append, ih, observePolyCode_length]
    change 6 * n + 6 = 6 * (n + 1)
    omega

private theorem prefixEventBound {base : Addr} (s : StreamingCall base) :
    (prefixEvents s).length ≤ 256 := by
  simp only [prefixEvents, initializedEvents, copiedEvents, openedEvents, List.length_append,
    observePolyCode_length, copiedEventLength]
  rcases s.opening.length with words | words <;> rw [words] <;> decide +kernel

theorem throughUpdates_matched {base : Addr} {s t : StreamingCall base} (h : PublicCall s t)
    (rightsS : ScopedPermissions s.scope s.cpu.mem) (rightsT : ScopedPermissions t.scope t.cpu.mem) :
    ∃ events x y, Streamed s x events ∧ Streamed t y events ∧
      events.length ≤ 20000 * s.message.bytes.size + 1325000 ∧
      (∀ r, PlatformRegister r → x.reg r = s.cpu.reg r) ∧
      (∀ r, PlatformRegister r → y.reg r = t.cpu.reg r) := by
  obtain ⟨ps⟩ := prefixReady s rightsS
  obtain ⟨pt⟩ := prefixReady t rightsT
  obtain ⟨prefixTrace, firstS, firstT, prefixS, prefixT, valueS, valueT, frameS, frameT, prefixBound, prefixPlatformS, prefixPlatformT⟩ :=
    updateChild_matched ps.resources.admit pt.resources.admit (prefixPublic h ps pt)
      ps.subset pt.subset ps.fits pt.fits
  obtain ⟨ms⟩ := messageReady s ps rightsS prefixS valueS frameS
  obtain ⟨mt⟩ := messageReady t pt rightsT prefixT valueT frameT
  have same : ms.events = mt.events := by
    rw [ms.observed, mt.observed, prefix_observed h rightsS rightsT,
      handoff_observed .message ((valueS.abi.pc.trans ps.link).trans (valueT.abi.pc.trans pt.link).symm)]
  obtain ⟨messageTrace, outS, outT, pathS, pathT, valueS, valueT, frameS, frameT, messageBound, messagePlatformS, messagePlatformT⟩ :=
    updateChild_matched ms.resources.admit mt.resources.admit (messagePublic h ms mt)
      ms.subset mt.subset ms.fits mt.fits
  refine ⟨ms.events ++ messageTrace, outS, outT,
    finishStreaming ms pathS valueS frameS, ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact finishStreaming mt pathT valueT frameT
  · have wrapper := prefixEventBound s
    have prefixBytes : s.prefixBytes.size ≤ 64 := by
      rcases s.prefixLength with h | h <;> omega
    change prefixTrace.length ≤ 20000 * s.prefixBytes.size + 22000 at prefixBound
    rw [ms.observed, List.length_append, List.length_append, List.length_append, observePolyCode_length]
    change (prefixEvents s).length + prefixTrace.length + 3 + messageTrace.length ≤ _
    omega

  · intro r h
    exact (messagePlatformS r h).trans ((handoff_platform .message firstS r h).trans
      ((prefixPlatformS r h).trans ((handoff_platform .prefix _ r h).trans (wrapperInit_platform _ _ r h))))
  · intro r h
    exact (messagePlatformT r h).trans ((handoff_platform .message firstT r h).trans
      ((prefixPlatformT r h).trans ((handoff_platform .prefix _ r h).trans (wrapperInit_platform _ _ r h))))

private theorem finalPublic {base : Addr} {s t : ClosingCall base} {x y : CPU} {events}
    (h : PublicCall s.toStreamingCall t.toStreamingCall)
    (ls : FinalReady s x events) (lt : FinalReady t y events) :
    Crypto.SHA512Final.RISCV64.PublicEntry
      (finalView base (finalArg x)) (finalView base (finalArg y)) s.fullInput t.fullInput :=
  ⟨h.fullCount, ls.sp.trans (h.frame.trans lt.sp.symm), ls.ctx.trans (h.frame.trans lt.ctx.symm),
    ls.output.trans (h.output.trans lt.output.symm), ls.link.trans lt.link.symm⟩

set_option maxRecDepth 8192 in
theorem finished_matched {base : Addr} {s t : ClosingCall base}
    (h : PublicCall s.toStreamingCall t.toStreamingCall)
    (rightsS : ScopedPermissions s.scope s.cpu.mem) (rightsT : ScopedPermissions t.scope t.cpu.mem) :
    ∃ events x y, Finished s x events ∧ Finished t y events ∧
      events.length ≤ 20000 * s.message.bytes.size + 1365600 ∧
      (∀ r, PlatformRegister r → x.reg r = s.cpu.reg r) ∧
      (∀ r, PlatformRegister r → y.reg r = t.cpu.reg r) := by
  obtain ⟨front, startS, startT, streamS, streamT, streamBound, streamPlatformS, streamPlatformT⟩ := throughUpdates_matched h rightsS rightsT
  obtain ⟨ls⟩ := finalReady s streamS rightsS
  obtain ⟨lt⟩ := finalReady t streamT rightsT
  have common : ls.events = lt.events := by
    rw [ls.observed, lt.observed, handoff_observed .final (streamS.pc.trans streamT.pc.symm)]
  obtain ⟨last, pathS, pathT, valueS, valueT, finalBound⟩ := final_serial_matched
    ls.admit lt.admit ls.rights lt.rights (finalPublic h ls lt)
    ls.chain lt.chain ls.tail lt.tail ls.even lt.even
  obtain ⟨outS, rS, regsS⟩ := ls.compose pathS valueS
  obtain ⟨outT, rT, regsT⟩ := lt.compose pathT valueT
  have leaving := return_observed (rS.pc.trans rT.pc.symm) (rS.sp.trans (h.frame.trans rT.sp.symm))
  refine ⟨_, returned outS, returned outT, rS.close rightsS, ?_, ?_, ?_, ?_⟩
  · rw [common, leaving]
    exact rT.close rightsT
  · rw [ls.observed, List.length_append, List.length_append, List.length_append,
      observePolyCode_length, observePolyCode_length]
    change front.length + 3 + last.length + 15 ≤ _
    omega

  · intro r h
    have core : outS.reg r = (Crypto.SHA512Final.RISCV64.done
        (finalView base (finalArg startS)) s.fullInput).reg r := by
      unfold CPU.reg
      exact congrArg (fun regs : Vector Addr 32 => if r = 0 then 0 else regs[r.toNat]) regsS
    exact (returned_platform _ r h).trans (core.trans ((Final.done_platform (finalView base (finalArg startS)) s.fullInput r h).trans
      ((handoff_platform .final startS r h).trans (streamPlatformS r h))))
  · intro r h
    have core : outT.reg r = (Crypto.SHA512Final.RISCV64.done
        (finalView base (finalArg startT)) t.fullInput).reg r := by
      unfold CPU.reg
      exact congrArg (fun regs : Vector Addr 32 => if r = 0 then 0 else regs[r.toNat]) regsT
    exact (returned_platform _ r h).trans (core.trans ((Final.done_platform (finalView base (finalArg startT)) t.fullInput r h).trans
      ((handoff_platform .final startT r h).trans (streamPlatformT r h))))

end Crypto.Ed25519.Hash.RISCV64
