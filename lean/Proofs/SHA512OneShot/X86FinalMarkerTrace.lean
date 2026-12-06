import Proofs.SHA512OneShot.X86CallerFinalizeTrace
import Proofs.Ed25519PublicKey.X86SHAFinalMarkerAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentDataGrants_fromObservations observedDataGrants fragmentPlacement_fromText)

private def markerEvents (pc context length : Val) : List Event :=
  [(pc, finalMarkerCode[0]!, []), (pc + 3#64, finalMarkerCode[1]!, []),
    (pc + 6#64, finalMarkerCode[2]!, []), (pc + 10#64, finalMarkerCode[3]!, [⟨false, context + 64#64, 8⟩]),
    (pc + 14#64, finalMarkerCode[4]!, []), (pc + 18#64, finalMarkerCode[5]!, [⟨true, context + 72#64 + (length &&& 127#64), 1⟩]),
    (pc + 23#64, finalMarkerCode[6]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem marker_observed (s : Cpu) (length : Val) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rdi + 64#64) = length) :
    blockObservation finalMarkerCode s = markerEvents s.rip (s.regs.get .rdi) length := by
  simp [blockObservation, finalMarkerCode, markerEvents, atBase, bufferIndex,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Scale.toVal, count, BitVec.add_assoc]

structure FinalMarkerMemory (base : Val) (auth : Authority) (s : Cpu) (length : Val) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 14#64
  live : s.ms = none
  count : s.mem.readSize .q (s.regs.get .rdi + 64#64) = length
  read : ∀ j < 8, canonical (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j)
  write : canonical (s.regs.get .rdi + 72#64 + (length &&& 127#64)) = true ∧ auth.writable (s.regs.get .rdi + 72#64 + (length &&& 127#64))

set_option maxRecDepth 8192 in
theorem finalMarker_fromMemory {base auth s length} (entry : FinalMarkerMemory base auth s length) :
    FinalAccess base auth s finalMarkerCode := by
  have grants : observedDataGrants auth finalMarkerCode s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalMarkerCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalMarkerCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [marker_observed s length entry.live entry.count] at listed
      change a ∈ [⟨false, s.regs.get .rdi + 64#64, 8⟩, ⟨true, s.regs.get .rdi + 72#64 + (length &&& 127#64), 1⟩] at listed
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      rcases listed with rfl | rfl
      · exact entry.read j fit
      · change j < 1 at fit
        have zero : j = 0 := by omega
        subst j
        simpa using entry.write
  exact fragmentPlacement_fromText (off := 14) (by decide +kernel) entry.pc entry.text entry.code grants
    (mark_effect s length entry.live entry.count).live

set_option maxRecDepth 8192 in
private theorem callerMarkerMemory {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded finalImage (base + 400#64) (callerFinalizeSaved s m)) :
    FinalMarkerMemory (base + 400#64) (logicalAuthority base s m extent) (callerFinalizeSaved s m)
      (BitVec.ofNat 64 m.bytes.size) := by
  let s' := callerFinalizeSaved s m
  let count := BitVec.ofNat 64 m.bytes.size
  have native := callerFinalizeSite call
  have access := callerPadInput call
  refine ⟨text, codeAuthority call finalImage 400 (by decide +kernel), (by rw [BitVec.add_assoc]; exact native.pc),
    native.live, access.countValue, ?_, ?_⟩
  · intro j fit
    rw [show s'.regs.get .rdi = _ from native.context]
    have countBase : s.regs.get .rsp - 264#64 + 64#64 = s.regs.get .rsp - 200#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [countBase]
    exact frameByte_read call 200 j (by decide) (by omega)
  · rw [show s'.regs.get .rdi = _ from native.context]
    have bufferBase : s.regs.get .rsp - 264#64 + 72#64 = s.regs.get .rsp - 192#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [bufferBase]
    have less : (count &&& 127#64).toNat < 128 := by
      rw [tailCount]
      exact Nat.mod_lt _ (by decide)
    have mask : BitVec.ofNat 64 (count &&& 127#64).toNat = count &&& 127#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change canonical (s.regs.get .rsp - 192#64 + (count &&& 127#64)) = true ∧ _
    rw [← mask]
    exact frameByte_write call 192 _ (by decide) (by omega)

set_option maxRecDepth 8192 in
theorem callerMarker_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (size : m.bytes.size = n.bytes.size)
    (textS : loaded finalImage (base + 400#64) (callerFinalizeSaved s m))
    (textT : loaded finalImage (base + 400#64) (callerFinalizeSaved t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerFinalizeSaved s m) es (padMark (callerFinalizeSaved s m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerFinalizeSaved t n) es (padMark (callerFinalizeSaved t n)) ∧
      es.length = 7 := by
  let u := callerFinalizeSaved s m
  let v := callerFinalizeSaved t n
  have a := callerMarkerMemory left textS
  have b := callerMarkerMemory right textT
  have ua := callerFinalizeSite left
  have vb := callerFinalizeSite right
  have geometry := ua.context.trans ((congrArg (fun p : Val => p - 264#64) sp).trans vb.context.symm)
  have obs : blockObservation finalMarkerCode u = blockObservation finalMarkerCode v := by
    rw [marker_observed u _ a.live a.count, marker_observed v _ b.live b.count,
      show u.rip = _ from a.pc, show v.rip = _ from b.pc, show u.regs.get .rdi = v.regs.get .rdi from geometry, size]
  obtain ⟨_, p, q⟩ := seedReplay_matched (finalMarker_fromMemory a) (finalMarker_fromMemory b) obs
  exact ⟨_, LinkedReplay.fromScalar (finalFetch base) p, LinkedReplay.fromScalar (finalFetch base) q, p.event_count⟩

end Crypto.SHA512OneShot.X86_64
