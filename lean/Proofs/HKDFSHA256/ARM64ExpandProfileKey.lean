import Proofs.HKDFSHA256.ARM64ExpandProfileCode
import Proofs.HKDFSHA256.ARM64ExpandKey

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 7200000

private theorem preserved_profile_slots :
    ∀ k : Fin 7, savedRegister (2 + k.val) = .gpr (BitVec.ofNat 5 (19 + k.val)) := by decide +kernel

theorem ProfileExpandCaller.normalize_key {fast os base s b prk info length authority}
    (c : ProfileExpandCaller fast os base s b prk info length authority)
    (checked : State)
    (prior : GrantsPreserved s.mem checked.cpu.mem)
    (images : ExpandImages fast os base checked.cpu.mem)
    (ready : PreflightResult base b s checked.cpu prk info length)
    (ok : expandStatus b prk info length = 0) :
    ∃ out trace, ProfileExpandPath fast os base authority (expandBorrowScope fast os base b) checked trace out ∧
      ExpandKeyResult base b s out.cpu prk info length ∧ ExpandImages fast os base out.cpu.mem ∧
      ∃ inner, EntryKeyPath fast os (expandProfileKeyBase base)
          ⟨keyArguments base checked.cpu, checked.fpcr⟩ prk b.prk.bytes authority inner out ∧
        trace = rangeEvents expand 0x70 3 checked.cpu ++ inner := by
  let current := checked.cpu
  let called := keyArguments base current
  let start : State := ⟨called, checked.fpcr⟩
  have destination := ready.destination
  rw [ok] at destination
  have setup := profile_expand_range destination.1 (by decide) images.wrapper (by decide +kernel)
    (expand_key_arguments base current destination.1) ready.live
  have stack : called.sp = localStack s := ready.sp
  have input : called.readReg64 .x0 = b.prk.base := ready.params.prk
  have output : called.readReg64 .x1 = localStack s + 96#64 := congrArg (· + 96#64) stack
  have typed : EncodedByteList called.mem b.prk.base prk := by
    rw [show called.mem = _ from ready.memory]
    apply c.data.prkBytes.preserved c.data.prkLayout c.data.prkFits c.valid.prk
    intro p inside
    exact c.spillFrame p (fun onStack => c.valid.stackInput.1 p ⟨c.savedInside p onStack, inside⟩)
  have before := images.localSteps setup.1
  obtain ⟨result, trace, keyRun, ⟨retSP, retPC, live, _, _, regs, _, _, _, _, normalized, preserved⟩, traced, _⟩ :=
    c.run_key start ⟨stack, input, output, rfl⟩ ready.live typed (prior.trans setup.1.entry_grants) before.key before.sha
  let out := result.cpu
  have retStack := retSP.trans stack
  have keep (i : Fin 7) :
      out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) = current.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) := by
    have slot : 2 + i.val < 12 := by have := i.isLt; omega
    have register := regs ⟨2 + i.val, slot⟩
    rw [preserved_profile_slots i] at register
    trans called.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))
    · exact register
    · have lo := i.isLt
      have distinct (r : Nat) (bound : r < 32) (outside : r < 19 ∨ 25 < r) :
          BitVec.ofNat 5 (19 + i.val) ≠ BitVec.ofNat 5 r := by
        intro eq
        have natural := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i.val < 2 ^ 5),
          Nat.mod_eq_of_lt (by omega : r < 2 ^ 5)] at natural
        omega
      simp [called, keyArguments, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr,
        distinct 0 (by decide) (.inl (by decide)), distinct 1 (by decide) (.inl (by decide)),
        distinct 30 (by decide) (.inr (by decide)), distinct 31 (by decide) (.inr (by decide))]


  have sizes := expand_profile_sizes fast
  have fit : profileKeyFrameBytes fast ≤ expandLower fast := by cases fast <;> decide
  have bytes := c.stackBytes
  unfold expandFrameBytes at bytes
  let work := regionSlice b.stack 128 (profileKeyFrameBytes fast)
  let block := regionSlice b.stack (expandLower fast + 96) 64
  have workEq : profileKeyFrame fast called = work := by
    rw [expand_frame_key_workspace fast s called stack, ← c.stackEq]
  have blockEq : keyOutput called = block := by
    rw [show keyOutput called = ⟨called.readReg64 .x1, 64⟩ from rfl, output]
    exact (c.localSlice 96 64).symm
  have membership (p : Addr) (outside : ¬ b.stack.Contains p) :
      ¬ (profileKeyFrame fast called).Contains p ∧ ¬ (keyOutput called).Contains p := by
    rw [workEq, blockEq]
    exact ⟨fun h => outside (regionSlice_inside _ _ _ c.valid.stack (by omega) p (show work.Contains p from h)),
      fun h => outside (regionSlice_inside _ _ _ c.valid.stack (by omega) p (show block.Contains p from h))⟩
  have stable (p : Addr) (outside : ¬ b.stack.Contains p) : out.mem.cells p = called.mem.cells p :=
    preserved p (membership p outside).1 (membership p outside).2
  have beforeReturn := before.kept c.shaValid (fun p code => stable p (fun stackHit => c.stackNotCode stackHit code))
  refine ⟨result, _, (ProfileExpandPath.localSteps setup.1 images.wrapper).append keyRun, ⟨retPC, retStack, live,
    ⟨(keep ⟨0, by decide⟩).trans ready.params.prk, (keep ⟨1, by decide⟩).trans ready.params.info,
      (keep ⟨2, by decide⟩).trans ready.params.scratch, (keep ⟨3, by decide⟩).trans ready.params.output,
      (keep ⟨4, by decide⟩).trans ready.params.length⟩,
    (keep ⟨6, by decide⟩).trans destination.2, ?_, ?_, ?_⟩, beforeReturn, _, traced, rfl⟩
  · simpa only [show start.cpu.readReg64 .x1 = localStack s + 96#64 from output] using normalized
  · intro p saved
    have workOff : ¬ (profileKeyFrame fast called).Contains p := by
      rw [workEq]
      exact fun h => regionSlices_disjoint _ 128 (profileKeyFrameBytes fast) (expandLower fast) 96 c.valid.stack
        (by omega) (by omega) p ⟨h, c.savedSlice ▸ saved⟩
    have blockOff : ¬ (keyOutput called).Contains p := by
      rw [blockEq]
      exact fun h => regionSlices_disjoint _ (expandLower fast) 96 (expandLower fast + 96) 64 c.valid.stack
        (by omega) (by omega) p ⟨c.savedSlice ▸ saved, h⟩
    exact (preserved p workOff blockOff).trans (congrArg (·.cells p) ready.memory)
  · intro p outside
    exact (stable p outside).trans
      ((congrArg (·.cells p) ready.memory).trans (c.spillFrame p (fun hit => outside (c.savedInside p hit))))

end Crypto.HKDFSHA256.ARM64
