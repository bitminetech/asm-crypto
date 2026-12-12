import Proofs.Ed25519PublicKey.X86QualifiedComposition
import Proofs.Ed25519PublicKey.X86SharedSHAFragment
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event platformState savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset returnCode returnSlots releaseFrame release_step
  restoredState return_run restored_stack_and_link restored_register restored_status restored_live)
open Crypto.HMACSHA256 (regionSlice_valid stackRegion_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)


private theorem zero_status (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s =
      {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.trunc, Value.writeView, Size.mask]

structure ReturnFrame (s ready : Cpu) : Prop where
  live : ready.ms = none
  stack : ready.regs.get .rsp = s.regs.get .rsp - 248#64
  link : ready.mem.readSize .q (ready.regs.get .rsp + 248#64) = s.mem.readSize .q (s.regs.get .rsp)
  canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  regs : ∀ i : Fin 6, ready.mem.readSize .q (ready.regs.get .rsp + 200#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
    s.regs.get (savedReg i)

structure CallerABI (s out : Cpu) : Prop where
  rsp : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none

private theorem returnABI (s ready : Cpu) (frame : ReturnFrame s ready) (zero : ready.regs.get .rax = 0#64) :
    CallerABI s (restoredState ready 200#64 7) := by
  have native := restored_stack_and_link ready 200#64 7
  refine ⟨?_, ?_, fun i => (restored_register ready 200#64 7 i).trans (frame.regs i),
    (restored_status ready 200#64 7).trans zero, (restored_live ready 200#64 7).trans frame.live⟩
  · rw [native.1, frame.stack, BitVec.add_assoc]
    change s.regs.get .rsp - 248#64 + 256#64 = _
    rw [show 256#64 = 248#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [native.2.1, BitVec.add_assoc]
    exact frame.link

def markResult (s : Cpu) := step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s

private theorem epilogueABI (s encoded : Cpu) (live : encoded.ms = none)
    (frame : ReturnFrame s (markResult encoded)) :
    CallerABI s (execute restore encoded) ∧ (execute restore encoded).mem = encoded.mem := by
  let ready := markResult encoded
  have step := zero_status encoded live
  have zero : ready.regs.get .rax = 0#64 := by
    unfold ready markResult
    rw [step, Regs.get_set_same]
  have same : ready.mem = encoded.mem := by
    unfold ready markResult
    rw [step]
  have target : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [BitVec.add_assoc]
    exact frame.link.symm ▸ frame.canonicalLink
  have returnShape : execute restore encoded = restoredState ready 200#64 7 := by
    change execute (returnCode 200#64 7) ready = _
    exact return_run ready 200#64 7 frame.live target
  rw [returnShape]
  exact ⟨returnABI s ready frame zero, (restored_stack_and_link ready 200#64 7).2.2.trans same⟩

set_option maxRecDepth 8192 in
theorem restoreAccess {auth s} (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 200#64 + 48#64)) = true)
    (saved : ∀ j < 56, canonical (s.regs.get .rsp + 200#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + 200#64 + BitVec.ofNat 64 j)) :
    observedDataGrants auth restore s ∧ (execute restore s).ms = none := by
  let masked := markResult s
  have status := zero_status s live
  have active : masked.ms = none := (congrArg Cpu.ms status).trans live
  have stack : masked.regs.get .rsp = s.regs.get .rsp := by
    rw [show masked = _ from status, Regs.get_set_ne _ _ _ _ (by decide)]
  have memory : masked.mem = s.mem := by rw [show masked = _ from status]
  have formed : canonical (masked.mem.readSize .q (masked.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [memory, stack]
    exact link
  have tail : observedDataGrants auth (returnCode 200#64 7) masked := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    rw [release_step masked 200#64 7 active]
    apply popAccesses (s := releaseFrame masked 200#64 7) returnSlots active
      (by
        intro slot h
        simp only [returnSlots, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    intro j fit
    have base : (releaseFrame masked 200#64 7).regs.get .rsp = s.regs.get .rsp + 200#64 := by
      simp only [releaseFrame, Regs.get_set_same, stack]
    rw [base]
    exact saved j fit
  have grants : observedDataGrants auth restore s := ⟨⟨[], rfl, by simp⟩, tail⟩
  have awake : (execute restore s).ms = none :=
    (congrArg Cpu.ms (return_run masked 200#64 7 active formed)).trans
      ((restored_live masked 200#64 7).trans active)
  exact ⟨grants, awake⟩

private theorem restoreBase {root before : Cpu}
    (stack : before.regs.get .rsp = root.regs.get .rsp - 248#64) :
    before.regs.get .rsp + 200#64 = savedBase root := by
  rw [stack, savedBase]
  bv_omega

theorem incomingLink {profile base} (c : Call profile base)
    {env : Environment (scope profile base c.cpu)} {tick events before}
    (ran : Scheduled profile base c.auth env tick c.cpu events before) :
    before.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) := by
  have same := readWordIn (callerReturn c.cpu) c.callerLinkValid 0 (by change 0 + 8 ≤ 8; decide)
    (fun _ h => ran.keepsShared c.layout (.inr (.inr (.inr (.inl h)))))
  simpa only [BitVec.add_zero] using same

private theorem restoreRead {profile base} (c : Call profile base)
    {before : Cpu} (stack : before.regs.get .rsp = c.cpu.regs.get .rsp - 248#64) :
    ∀ j < 56, canonical (before.regs.get .rsp + 200#64 + BitVec.ofNat 64 j) = true ∧
      (wrapperAuthority profile base c.cpu c.auth).readable (before.regs.get .rsp + 200#64 + BitVec.ofNat 64 j) := by
  intro j fit
  rw [restoreBase stack]
  by_cases inSaved : j < 48
  · have valid := regionSlice_valid (rootFrame c.cpu) 1368 48
      (stackRegion_valid _ _ c.layout.stackSpace) (by change _ ≤ 1416; decide)
    have covered : (savedArea c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 j) := by
      rw [← savedArea_base c.layout]
      exact caller_region_contains_offset _ valid j inSaved
    have held := savedProtected c.layout covered
    exact ⟨c.layout.canonical _ held, held, c.layout.readStack _ (savedStack c.layout covered)⟩
  · have addr : savedBase c.cpu + BitVec.ofNat 64 j =
        (callerReturn c.cpu).base + BitVec.ofNat 64 (j - 48) := by
      unfold callerReturn savedBase
      have sum : j = 48 + (j - 48) := by omega
      conv_lhs => rw [sum, BitVec.ofNat_add, ← BitVec.add_assoc]
      change c.cpu.regs.get .rsp - 48#64 + 48#64 + BitVec.ofNat 64 (j - 48) = _
      rw [BitVec.sub_add_cancel]
    rw [addr]
    have covered := caller_region_contains_offset (callerReturn c.cpu) c.callerLinkValid (j - 48)
      (by change j - 48 < 8; omega)
    have held : (scope profile base c.cpu).protected ((callerReturn c.cpu).base + BitVec.ofNat 64 (j - 48)) :=
      .inl (.inr (.inr (.inr (.inl covered))))
    exact ⟨c.layout.canonical _ held, held, c.callerLinkRead _ covered⟩

set_option maxRecDepth 16000 in
theorem leaveReplay {profile base} (c : Call profile base) {before : Cpu}
    (text : WrapperText base before c.auth) (pc : before.rip = base + 66#64) (live : before.ms = none)
    (stack : before.regs.get .rsp = c.cpu.regs.get .rsp - 248#64)
    (link : before.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)) :
    CallerReplay base (wrapperAuthority profile base c.cpu c.auth) before
      (observeScalarCode restore before) (execute restore before) := by
  have canonicalLink : canonical (before.mem.readSize .q (before.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [stack, BitVec.add_assoc, show (200#64 : Val) + 48#64 = 248#64 from rfl, BitVec.sub_add_cancel, link]
    exact c.callerLink
  obtain ⟨data, awake⟩ := restoreAccess live canonicalLink (restoreRead c stack)
  have place := fragmentPlacement_fromText (image := entryImage) (decoder := decode) (off := 66)
    (code := restore) (by decide +kernel) pc text.loaded (wrapperCode c.layout text) data awake
  have path := Crypto.SHA512Block.X86_64.seedReplay_observed place
  rw [PointEncode.X86_64.blockObservation_eq_scalar] at path
  exact CallerReplay.scalar path

private theorem serialLeaveABI {profile base} (c : Call profile base) {before : Cpu}
    (live : before.ms = none) (stack : before.regs.get .rsp = c.cpu.regs.get .rsp - 248#64)
    (link : before.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp))
    (saved : Saved c.cpu before) :
    CallerABI c.cpu (execute restore before) ∧ (execute restore before).mem = before.mem := by
  have marked : markResult before =
      {before with regs := before.regs.set .rax 0#64, rip := before.rip + 5#64} := zero_status before live
  have frame : ReturnFrame c.cpu (markResult before) := by
    rw [marked]
    refine ⟨live, ?_, ?_, c.callerLink, ?_⟩
    · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
      exact stack
    · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), stack, BitVec.sub_add_cancel]
      exact link
    · intro i
      rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), restoreBase stack]
      exact saved i
  exact epilogueABI c.cpu before live frame

theorem leaveEvents_public {a b : Cpu} (pc : a.rip = b.rip) (stack : a.regs.get .rsp = b.regs.get .rsp)
    (liveA : a.ms = none) (liveB : b.ms = none) : observeScalarCode restore a = observeScalarCode restore b := by
  change (a.rip, _, []) :: observeScalarCode (returnCode 200#64 7) (markResult a) =
    (b.rip, _, []) :: observeScalarCode (returnCode 200#64 7) (markResult b)
  unfold markResult
  rw [zero_status _ liveA, zero_status _ liveB]
  refine congrArg₂ List.cons (by rw [pc]) (callerReturn_tracePublic 200#64 7 ?_ ?_ liveA liveB)
  · exact congrArg (· + 5#64) pc
  · simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), stack]

def bound := 903751 + PointEncode.X86_64.instructionBound

structure Result {profile : LinkProfile} {base : Val} (c : Call profile base) (out : Cpu) : Prop where
  abi : CallerABI c.cpu out
  platform : platformState out = platformState c.cpu
  output : FePow.X86_64.fieldAt out (outputRegion c.cpu).base = rfcPublicKey c.seed
  shared : ∀ p, (scope profile base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem Call.physicalResult {profile base} (c : Call profile base)
    (env : Environment (scope profile base c.cpu)) (tick : Nat) :
    ∃ out events, events.length ≤ bound ∧ Scheduled profile base c.auth env tick c.cpu events out ∧ Result c out := by
  obtain ⟨before, front, count, pre, pc, live, stack, saved, output⟩ := c.throughEncode env tick
  have text := c.wrapper.advance pre c.layout
  have link := incomingLink c pre
  have path := leaveReplay c text pc live stack link
  obtain ⟨out, tail, ip, registers, running, kept⟩ := path.runInCaller text env (tick + front.length)
  have whole := pre.append tail
  obtain ⟨abi, memory⟩ := serialLeaveABI c live stack link saved
  refine ⟨out, _, ?_, whole, ⟨⟨?_, ip.trans abi.link, ?_, ?_, running.trans abi.live⟩, whole.platform,
    ?_, fun _ shared => whole.keepsShared c.layout shared⟩⟩
  · simp only [bound, List.length_append]
    change front.length + 9 ≤ _
    omega
  · exact (congrArg (fun r => r.get .rsp) registers).trans abi.rsp
  · intro i
    exact (congrArg (fun r => r.get (savedReg i)) registers).trans (abi.regs i)
  · exact (congrArg (fun r => r.get .rax) registers).trans abi.status
  · refine Eq.trans (FePow.X86_64.field_eq_of_bytes out before (outputRegion c.cpu).base ?_) output
    intro i
    have h := caller_region_contains_offset _ c.output i.val i.isLt
    have same := kept _ (.inr (.inr h))
    rwa [memory] at same

end Crypto.Ed25519.PublicKey.X86_64.Qualified
