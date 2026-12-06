import Proofs.BlsFpSqrt.ARMReturn

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (WordGrants pairCode)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs writeWords writeWords_canRead)
open Crypto.Poly1305.ARM64 (run_append)

def epilogue (s : State) : State := restoreState (released s) 96#64

def resultState (s : State) (ok : Bool) : State :=
  epilogue (reported (if ok then copied s else s) (if ok then 0 else 10))

theorem copy_stack (s : State) : (copied s).sp = s.sp := rfl

theorem copied_running (s : State) : (copied s).status = s.status := rfl

private theorem report_grants (s : State) (g : ReturnGrants s) (code : BitVec 16) :
    ReturnGrants (reported s code) :=
  ⟨g.aligned, g.read⟩

theorem successful_path (s : State) (g : WordGrants s.mem s.sp (s.readReg64 .x19) 6)
    (r : ReturnGrants (copied s)) : runDecoded success s = resultState s true := by
  have shape : success = (copySetup ++ pairCode 3) ++ ([setStatus 0] ++ cleanup) := by
    rw [return_shape.1, List.append_assoc]
  rw [shape, run_append, copy_effect s g, run_append, status_effect,
    cleanup_effect _ (report_grants _ r _)]
  rfl

theorem failed_path (s : State) (g : ReturnGrants s) :
    runDecoded failure s = resultState s false := by
  rw [return_shape.2, run_append, status_effect, cleanup_effect _ (report_grants _ g _)]
  rfl

theorem failure_memory (s : State) : (resultState s false).mem = s.mem := rfl

theorem success_memory (s : State)
    (src : (⟨s.sp, 48⟩ : Region).Valid)
    (dst : (⟨s.readReg64 .x19, 48⟩ : Region).Valid)
    (disjoint : (⟨s.sp, 48⟩ : Region).Disjoint ⟨s.readReg64 .x19, 48⟩) :
    (resultState s true).mem = writeWords s.mem (s.readReg64 .x19)
      (fun i => s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i))) 6 :=
  copy_memory s src dst disjoint

theorem success_grants (s : State) (g : ReturnGrants s)
    (src : (⟨s.sp, 48⟩ : Region).Valid)
    (dst : (⟨s.readReg64 .x19, 48⟩ : Region).Valid)
    (disjoint : (⟨s.sp, 48⟩ : Region).Disjoint ⟨s.readReg64 .x19, 48⟩) :
    ReturnGrants (copied s) := by
  refine ⟨by rw [copy_stack]; exact g.aligned, ?_⟩
  intro i
  rw [copy_stack, copy_memory s src dst disjoint]
  exact writeWords_canRead _ _ _ _ _ _ (g.read i)

theorem final_stack (s : State) (ok : Bool) :
    (resultState s ok).sp = s.sp + 192#64 := by
  cases ok <;> change s.sp + 96#64 + 96#64 = _ <;> rw [BitVec.add_assoc] <;> rfl

theorem final_status (s : State) (ok : Bool) :
    (resultState s ok).readReg64 .x0 = if ok then 0#64 else 10#64 := by
  cases ok <;> rfl

theorem final_running (s : State) (ok : Bool) : (resultState s ok).status = s.status := by
  cases ok <;> rfl

end Crypto.BlsFpSqrt.ARM64
