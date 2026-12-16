import Proofs.KzgExtendedCells.ARMStart
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.HMACSHA256.ARM64FrameTrace
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation SameCellsOn
  observedAccessEvent projection_read64 caller_region_contains_offset caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_write restore_linked_path)
open Crypto.HMACSHA256.ARM64 (savedRegister decodedEvents)

open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents saveCode save_code_events decodedEvents_append enter_code enteredState)
open Crypto.X25519.Mul.ARM64 (mov movz)

def enterTrace (base sp : Word) :=
  frameEnterEvents base sp 96 ++
    [straightObs (base + 28#64) (sp - 96#64),straightObs (base + 32#64) (sp - 96#64),
     straightObs (base + 36#64) (sp - 96#64),straightObs (base + 40#64) (sp - 96#64),
     straightObs (base + 44#64) (sp - 96#64)]

theorem enter_path {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) (save : SaveGrants s) :
    LinkedExecution (imageAt base) s (enterTrace base s.sp) (saved s) := by
  have run := straight enter_checked (base := base) (s := s) (by simpa using pc) loaded
    (by rw [enter_effect s save];exact live)
  rw [enter_effect s save] at run
  have trace : decodedEvents enterCode s = enterTrace base s.sp := by
    rw [enterCode,decodedEvents_append,save_code_events s 96 save.aligned save.saveAligned save.writes,
      enter_code s 96 save.aligned save.saveAligned save.writes]
    let t := enteredState s 96
    change _ ++ [straightObs t.pc t.sp,straightObs (t.pc + 4#64) t.sp,
      straightObs (t.pc + 4#64 + 4#64) t.sp,straightObs (t.pc + 4#64 + 4#64 + 4#64) t.sp,
      straightObs (t.pc + 4#64 + 4#64 + 4#64 + 4#64) t.sp] = _
    simp [enterTrace,t,enteredState,pc,BitVec.add_assoc]
  rw [trace] at run
  exact run

theorem Invocation.wrapper_owned {base : Word} {s : State} (c : Invocation base s) :
    ∀ e ∈ enterTrace base s.sp, CallAccess (scope base s) (observedAccessEvent e) := by
  let small := view (scope base s) s
  have clipped := restricted_scope (scope base s) s.mem
  have permissions : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope base s) small.mem :=
    ⟨clipped.read, clipped.exec, clipped.write⟩
  have stores : (Crypto.Kzg.FrPow.ARM64.SaveGrants small) := by
    refine ⟨c.saves.aligned, c.saves.saveAligned, ?_⟩
    intro i
    change (restrictMem (scope base s) s.mem).canWrite (localStack s + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [← saved_base]
    exact caller_region_write _ _ c.saved_valid
      (fun p hit => restrict_byte_write (sc := scope base s) (.inl (c.saved_inside p hit)) (c.stackWrite p (c.saved_inside p hit)))
      _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  have image : (imageAt base .wrapper).CodeLoaded small.mem := by
    apply code_view (c.code .wrapper)
    intro i fit
    have listed : codeRegion base ∈ fixedRegions base s := List.mem_cons_self
    exact .inl ⟨codeRegion base, listed, caller_region_contains_offset _ (c.fixedValid _ listed) i fit⟩

  have path := enter_path (s := small) c.pc image c.live stores
  exact path.borrowed_accesses permissions

end Crypto.Kzg.ExtendedCells.ARM64
