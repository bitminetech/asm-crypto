import Proofs.SHA512Block.ARM64SeedFrame
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace

namespace Crypto.SHA512Block.ARM64

open Crypto.HMACSHA256.ARM64 (decodedEvents save_code_events restore_code_events savedRegister frameEnterEvents frameReturnEvents)
open Crypto.Ed25519.PublicKey.ARM64 (callerEnter_tracePublic callerLeave_tracePublic)
open Crypto.Reference.SHA512Block (Word)

theorem seedFrame_savePublic (f : SeedRoutine) {s t : Arm64.State}
    (a : SeedFrameGrants s) (b : SeedFrameGrants t) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents f.save s = decodedEvents f.save t := by
  cases f
  · exact callerEnter_tracePublic 208 pc sp a.aligned b.aligned a.bottom b.bottom a.write b.write
  all_goals
    rw [SeedRoutine.save, save_code_events _ _ a.aligned a.bottom a.write,
      save_code_events _ _ b.aligned b.bottom b.write, pc, sp]

private theorem seedReadyFrame {f : SeedRoutine} {s ready : Arm64.State} (a : SeedFrameReturn f s ready) :
    ready.sp + f.locals = s.sp - 96#64 := by rw [a.stack, BitVec.sub_add_cancel]

private theorem seedSavedLink {f : SeedRoutine} {s ready : Arm64.State} (a : SeedFrameReturn f s ready) :
    ready.mem.read64 (ready.sp + f.locals + 8#64) = s.readReg64 .lr := by
  rw [seedReadyFrame a]
  exact a.words ⟨1, by decide⟩

theorem seedFrame_restorePublic (f : SeedRoutine) {s t u v : Arm64.State}
    (a : SeedFrameReturn f s u) (b : SeedFrameReturn f t v)
    (pc : u.pc = v.pc) (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    decodedEvents f.restore u = decodedEvents f.restore v := by
  have sameSP := a.stack.trans ((congrArg (fun r => r - 96#64 - f.locals) sp).trans b.stack.symm)
  have link := (seedSavedLink a).trans (lr.trans (seedSavedLink b).symm)
  cases f
  · apply callerLeave_tracePublic 208 pc sameSP
    · change ((u.sp + SeedRoutine.wrapper.locals) &&& 15#64 == 0#64) = true
      rw [seedReadyFrame a]
      exact beq_iff_eq.mpr a.aligned
    · change ((v.sp + SeedRoutine.wrapper.locals) &&& 15#64 == 0#64) = true
      rw [seedReadyFrame b]
      exact beq_iff_eq.mpr b.aligned
    · intro i
      change u.mem.canRead (u.sp + SeedRoutine.wrapper.locals + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [seedReadyFrame a]
      exact a.read i
    · intro i
      change v.mem.canRead (v.sp + SeedRoutine.wrapper.locals + BitVec.ofNat 64 (8 * i.val)) 8 = true
      rw [seedReadyFrame b]
      exact b.read i
    · exact link
  all_goals
    have uSP : u.sp = s.sp - 96#64 := by simpa [SeedRoutine.locals] using a.stack
    have vSP : v.sp = t.sp - 96#64 := by simpa [SeedRoutine.locals] using b.stack
    have us : u.spAligned = true := by
      unfold Arm64.State.spAligned
      rw [uSP, a.aligned]
      rfl
    have vs : v.spAligned = true := by
      unfold Arm64.State.spAligned
      rw [vSP, b.aligned]
      rfl
    have ra : ∀ i : Fin 12, u.mem.canRead (u.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      intro i; rw [uSP]; exact a.read i
    have rb : ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      intro i; rw [vSP]; exact b.read i
    have lr' : u.mem.read64 (u.sp + 8#64) = v.mem.read64 (v.sp + 8#64) := by
      simpa [SeedRoutine.locals] using link
    rw [SeedRoutine.restore, restore_code_events _ _ us ra, restore_code_events _ _ vs rb, lr', pc, sameSP]

end Crypto.SHA512Block.ARM64
