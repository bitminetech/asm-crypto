import Proofs.Ed25519PointAdd.ARM64Trace
import Proofs.Ed25519PointAdd.ARM64Ambient

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (releaseLocals release_locals addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameReturnEvents restore_code_events restoreState)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_reg view_sp restore_linked_path)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem childPublic {base : Word} {c d : Invocation base} {s t outS outT : State} {i : Cursor}
    (a : ChildTrace c s outS i) (b : ChildTrace d t outT i)
    (same : PublicRegisters [0, 1, 2, 30] (childEntry i s) (childEntry i t)) :
    a.events = b.events := by
  have left := a.replay
  have right := b.replay
  cases op : (stage i).operation <;> rw [op] at left right
  · exact Crypto.Ed25519.FeMul.ARM64.public_trace left right same
  · exact Crypto.Ed25519.Add.ARM64.public_trace left right same
  · exact Crypto.Ed25519.Sub.ARM64.public_trace left right same

theorem pairedPrefix {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (n : Nat) (within : n ≤ 18) :
    ∃ s t events, LinkedExecution (image base) c.cpu events s ∧ LinkedExecution (image base) d.cpu events t ∧
      AtIndex c n s ∧ AtIndex d n t ∧
      (0 < n → s.readReg64 .x0 = 0) ∧ (0 < n → t.readReg64 .x0 = 0) := by
  induction n with
  | zero =>
    obtain ⟨a, pa, _, ea, ha⟩ := captureBoundary c
    obtain ⟨b, pb, _, eb, hb⟩ := captureBoundary d
    have e : a = b := ha.trans ((capturePublic same).trans hb.symm)
    exact ⟨_, _, a, pa, e.symm ▸ pb, ea, eb, fun h => (by omega : False).elim, fun h => (by omega : False).elim⟩
  | succ n ih =>
    obtain ⟨s, t, head, pa, pb, ea, eb, _, _⟩ := ih (by omega)
    let i : Cursor := ⟨n, by omega⟩
    obtain ⟨s', a, ea', eaEvents, sa, _, fa⟩ := nextStage i ea
    obtain ⟨t', b, eb', ebEvents, sb, _, fb⟩ := nextStage i eb
    have common := stagePublic same i ea.boundary eb.boundary
    have dispatch : eaEvents = ebEvents := fa.trans (common.1.trans fb.symm)
    have child := childPublic a b common.2
    rw [← dispatch, ← child] at sb
    exact ⟨s', t', _, pa.append sa, pb.append sb, ea', eb', fun _ => a.status, fun _ => b.status⟩

theorem returnPublicShape {base : Word} {c : Invocation base} {s : State} (tail : AtIndex c 18 s)
    (zero : s.readReg64 .x0 = 0) :
    decodedEvents returnCode s =
      instructionObservation (addImm .sp .sp 576#12) s ::
        frameReturnEvents (s.pc + 4#64) (s.sp + 576#64) 96#64 (c.cpu.readReg64 .lr) := by
  let released := releaseLocals s 576#12
  have form := restore_code_events released 96#64 (returnGrants tail).1 (returnGrants tail).2
  have link : released.mem.read64 (released.sp + 8#64) = c.cpu.readReg64 .lr := by
    have back := (returnRegisters tail zero).1
    rw [returnExact tail] at back
    exact back
  change instructionObservation (addImm .sp .sp 576#12) s ::
    decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64)
      (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 576#12) s) = _
  rw [release_locals, form, link]
  rfl

theorem serialPaired {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    ∃ s t events, LinkedExecution (image base) c.cpu events s ∧ LinkedExecution (image base) d.cpu events t := by
  obtain ⟨s, t, events, one, two, ea, eb, za, zb⟩ := pairedPrefix same 18 (by decide)
  obtain ⟨a, sa, _, fa⟩ := returnReplay ea
  obtain ⟨b, sb, _, fb⟩ := returnReplay eb
  have pc := ea.pc.trans eb.pc.symm
  have sp : s.sp = t.sp := ea.stack.trans ((congrArg (· - 672#64) same.stack).trans eb.stack.symm)
  have h : a = b := by
    rw [fa, fb, returnPublicShape ea (za (by decide)), returnPublicShape eb (zb (by decide)), addImm,
      sp_immediate_observation_eq .ADD 576#12 false _ _ pc sp, pc, sp, same.link]
  rw [← h] at sb
  exact ⟨_, _, _, one.append sa, two.append sb⟩

theorem actualPaired {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (envC : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (envD : BorrowEnvironment (borrow base d.cpu) (fun _ => True)) :
    ∃ outC outD events, LinkedSchedule (image base) envC 0 c.cpu events outC ∧
      LinkedSchedule (image base) envD 0 d.cpu events outD := by
  have viewSame : SamePublic c.clipped d.clipped :=
    ⟨same.stack, (congrArg Region.base (viewInputRegion _ _)).trans (same.input.trans (congrArg Region.base (viewInputRegion _ _)).symm),
      (congrArg Region.base (viewRightRegion _ _)).trans (same.right.trans (congrArg Region.base (viewRightRegion _ _)).symm),
      (congrArg Region.base (viewOutputRegion _ _)).trans (same.output.trans (congrArg Region.base (viewOutputRegion _ _)).symm),
      (view_reg _ _ _).trans (same.link.trans (view_reg _ _ _).symm)⟩
  obtain ⟨_, _, events, smallC, smallD⟩ := serialPaired viewSame
  have ownedC := smallC.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  have ownedD := smallD.borrowed_accesses (view_scoped (borrow base d.cpu) d.cpu.mem)
  obtain ⟨_, pathC, _, _⟩ := restore_linked_path smallC c.cpu rfl
  obtain ⟨_, pathD, _, _⟩ := restore_linked_path smallD d.cpu rfl
  obtain ⟨outC, realC, _, _⟩ := pathC.scheduled_owned envC ownedC 0 c.cpu rfl (fun _ _ => rfl)
  obtain ⟨outD, realD, _, _⟩ := pathD.scheduled_owned envD ownedD 0 d.cpu rfl (fun _ _ => rfl)
  exact ⟨outC, outD, events, realC, realD⟩

#print axioms actualPaired

end Crypto.Ed25519.PointAdd.ARM64
