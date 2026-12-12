import Proofs.KzgValidateG1.X86Output
import Proofs.BlsKeyValidate.X86Exit

set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsKeyValidate.X86_64 (stored_frame)
open Crypto.BlsG1Uncompress.X86_64 (CallerABI callerEncoded callerPoint callerLink callerOutput)
open Crypto.BlsKeyValidatePoint.X86_64 (SamePublic)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)

structure Result (s t : Cpu) : Prop where
  abi : CallerABI s t
  platform : platformState t = platformState s
  status : t.regs.get .rax = KzgValidateG1.status (callerEncoded s)
  success : ∀ p, reference (callerEncoded s) = some p → callerPoint s t = p
  frame : ∀ p, ¬(workStack s).Contains p → (reference (callerEncoded s) = none ∨ ¬(output s).Contains p) →
    t.mem.read p = s.mem.read p

theorem widen_child {adx base s t u actual es}
    (walk : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (pointBase base))
      (childAuthority adx base s t actual) t es u) :
    LinkedReplay (family adx base) (authority adx base s actual) t es u :=
  (BlsKeyValidatePoint.X86_64.weaken walk (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1)).sumRight _

private theorem saved_child {adx base s t u actual es}
    (r : Resources adx base s actual) (entry : Entered base s t)
    (entryMem : t.mem = (pushedMemory s 6).writeSize .q (s.regs.get .rsp - 64#64) (pointLink base))
    (walk : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (pointBase base))
      (childAuthority adx base s t actual) t es u) :
    ∀ p, (slots s).Contains p → u.mem.read p = (pushedMemory s 6).read p := by
  intro p keep
  obtain ⟨_, work, link, dest⟩ := child_regions entry
  have valid := work_valid r.room
  have apart lo bytes (hk : lo + bytes ≤ 2520) (notEmpty : 0 < bytes)
      (hit : (slice (workStack s) lo bytes).Contains p) : False := by
    exact slices_disjoint _ _ _ _ _ valid hk (by decide : 2520 + 48 ≤ 2568)
      notEmpty (by decide) p ⟨hit,keep⟩
  have same := walk.keeps_unwritable p (fun w => by
    have owns : (BlsKeyValidatePoint.X86_64.workStack t).Contains p ∨ (callerOutput t).Contains p := w.2
    rcases owns with workHit | outHit
    · exact apart 0 2504 (by decide) (by decide) (work ▸ workHit)
    · exact r.outputSeparate p ⟨slots_inside r p keep, dest ▸ outHit⟩)
  have noLink : ¬(callerLink t).Contains p := fun hit => apart 2504 8 (by decide) (by decide) (link ▸ hit)
  rw [same, entryMem, ← entry.stack]
  exact stored_frame _ (callerLink t)
    (link.symm ▸ slice_valid _ _ _ valid (by decide : 2504 + 8 ≤ 2568) (by decide)) rfl _ _ noLink

private theorem entry_unchanged {adx base s t actual}
    (r : Resources adx base s actual) (entry : Entered base s t)
    (entryMem : t.mem = (pushedMemory s 6).writeSize .q (s.regs.get .rsp - 64#64) (pointLink base))
    (p : Val) (outside : ¬(workStack s).Contains p) : t.mem.read p = s.mem.read p := by
  obtain ⟨_, _, link, _⟩ := child_regions entry
  have notLink : ¬(callerLink t).Contains p := fun hit =>
    outside (slice_inside _ _ _ (work_valid r.room) (by decide : 2504 + 8 ≤ 2568) (by decide) p (link ▸ hit))
  rw [entryMem, ← entry.stack]
  have frame := stored_frame (pushedMemory s 6) (callerLink t)
    (link.symm ▸ slice_valid _ _ _ (work_valid r.room) (by decide : 2504 + 8 ≤ 2568) (by decide)) rfl (pointLink base) p notLink
  have keep := frame_saved_outside .key s p (by
    have delta := caller_outside_delta _ (slots_valid r) p (fun h => outside (slots_inside r p h))
    simpa only [slots_base] using delta)
  rw [frame_saved_memory] at keep
  exact frame.trans keep

theorem finite_return {adx base s t u actual pathEvents childEvents}
    (r : Resources adx base s actual) (no : ¬isInfinity (callerEncoded s))
    (entry : Entered base s t)
    (entryMem : t.mem = (pushedMemory s 6).writeSize .q (s.regs.get .rsp - 64#64) (pointLink base))
    (front : LinkedReplay (family adx base) (authority adx base s actual) s pathEvents t)
    (walk : LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (pointBase base))
      (childAuthority adx base s t actual) t childEvents u)
    (value : BlsKeyValidatePoint.X86_64.Result t u) :
    LinkedReplay (family adx base) (authority adx base s actual) s
      ((pathEvents ++ childEvents) ++ finishTrace base (s.regs.get .rsp) false) (execute finish u) ∧
      Result s (execute finish u) := by
  have pc : u.rip = base + BitVec.ofNat 64 (finishOffset false) := by
    rw [value.abi.returnPC, entry.link]; rfl
  have sp : u.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [value.abi.stack, entry.stack]
    bv_omega
  have joined := front.append (widen_child walk)
  obtain ⟨close, ret⟩ := restore r false joined pc sp value.abi.live (saved_child r entry entryMem walk)
  have exactSpec : reference (callerEncoded s) = BlsKeyValidatePoint.reference (callerEncoded t) := by
    rw [child_bytes r entry front]
    exact reference_other (fun h => no (isInfinity_iff.mpr h))
  have all := joined.append close
  refine ⟨all, ⟨ret.abi, all.keeps_platform, ?_, ?_, ?_⟩⟩
  · rw [ret.value, value.status, KzgValidateG1.status, BlsKeyValidatePoint.status, exactSpec]
  · intro p hit
    unfold callerPoint
    rw [ret.memory, ← entry.output]
    exact value.success p (exactSpec ▸ hit)
  · intro p outside frame
    rw [ret.memory]
    by_cases inside : (output s).Contains p
    · have miss : BlsKeyValidatePoint.reference (callerEncoded t) = none :=
        exactSpec ▸ frame.resolve_right (fun h => h inside)
      have touched : (callerOutput t).Contains p := by simpa only [callerOutput, entry.output, output] using inside
      exact (value.rollback miss p touched).trans (entry_unchanged r entry entryMem p outside)
    · exact joined.keeps_unwritable p (fun w => w.2.elim outside inside)

end Crypto.KzgValidateG1.X86_64
