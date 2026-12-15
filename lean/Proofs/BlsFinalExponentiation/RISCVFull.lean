import Proofs.BlsFinalExponentiation.RISCVSerial
import Proofs.BlsFinalExponentiation.RISCVSail

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_exec restore_replay)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

inductive FullPath (start : CPU) : CPU → List (List Observation) → CPU → Prop where
  | nil (s : CPU) : FullPath start s [] s
  | wrapper {s t : CPU} {e}
      (run : Replay riscvInstructions start.pc s e t) : FullPath start s (nativeEvents e) t
  | inverse {child s t : CPU} {e} (pc : child.pc = (inverseAnchor start).pc)
      (run : BlsFp12Inverse.RISCV64.FullPath child s e t) : FullPath start s (nativeEvents e) t
  | multiply {child s t : CPU} {e} (pc : child.pc = (multiplyAnchor start).pc)
      (run : BlsFp12MulStandard.RISCV64.FullPath child s e t) : FullPath start s (nativeEvents e) t
  | conjugate {child s t : CPU} {e} (pc : child.pc = (conjugateAnchor start).pc)
      (run : BlsFp12Conjugate.RISCV64.Path child s e t) : FullPath start s (nativeEvents e) t
  | frobenius {s t : CPU} {e}
      (run : BlsFp12Frobenius.RISCV64.Path (frobeniusAnchor start).pc s e t) : FullPath start s e t
  | power {child s t : CPU} {e} (pc : child.pc = (powerAnchor start).pc)
      (run : BlsFp12CyclotomicPow.RISCV64.Path child s e t) : FullPath start s (nativeEvents e) t
  | append {s mid t : CPU} {e f} (first : FullPath start s e mid) (last : FullPath start mid f t) :
      FullPath start s (e ++ f) t

variable {sc : BorrowScope} {start s t current full : CPU} {events : List (List Observation)}

theorem Path.restore (path : Path start sc s events t) (place : Placement start sc)
    (perm : ScopedPermissions sc s.mem) (env : MemorySchedule sc.protected) (tick : Nat)
    (small : s = view sc full) (agree : BorrowAgreement sc.protected full current)
    {m : Crypto.RISCV64.SailPort.Machine} (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ raw final out, FullPath start full events raw ∧ t = view sc raw ∧
      (∀ p, ¬sc.exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      SailPath env tick m current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement sc.protected raw out := by
  induction path generalizing tick current full m with
  | nil => exact ⟨_,m,current,.nil _,small,fun _ _ => rfl,.nil _ _ _,state,fun _ _ => rfl,agree⟩
  | wrapper loaded exec run =>
    have rights := run.borrowed_accesses perm
    obtain ⟨raw,replay,seen,frame⟩ := restore_replay run full small
    obtain ⟨out,scheduled,same⟩ := replay.scheduled env tick agree
      (fun e he a ha => within_scope (rights e he a ha)) (fun j h => place.held j (by omega))
    rw [small,view_mem] at loaded exec
    rw [restricted_exec place.held] at exec
    have code : ScheduledCode env riscvInstructions start.pc current := by
      refine ⟨?_,⟨place.wrapper,?_,wrapper_sail.packed⟩,fun j h => place.held j (by omega),?_⟩
      · intro j h
        have equal := agree.memory _ (place.held j (by omega))
        have value := loaded j h
        change UInt8.ofBitVec ((BlsFp6Mul.RISCV64.restrictMem sc full.mem).read8 _) = _ at value
        rw [restricted_read8] at value
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ equal.symm)).trans value
      · have equal (j : Nat) (fits : j < byteLength riscvInstructions + 2) := agree.memory _ (place.held j fits)
        exact (canExec_cells_eq _ _ _ _ equal).symm.trans exec
      · intro k cpu old
        have equal (j : Nat) (fits : j < byteLength riscvInstructions + 2) :=
          env.preserves k cpu _ (place.held j fits)
        exact (canExec_cells_eq _ _ _ _ equal).symm.trans old
    obtain ⟨final,retired,after,keep⟩ := scheduled.to_sail wrapper_sail code place.ram rights board state
    exact ⟨raw,final,out,.wrapper replay,seen,frame,.scalar retired,after,keep,same⟩
  | inverse pc ambient run =>
    subst sc
    obtain ⟨raw,final,out,serial,seen,frame,retired,after,keep,same⟩ :=
      BlsFp12Inverse.RISCV64.scheduled_full run env place.ram tick small board state agree
    exact ⟨raw,final,out,.inverse pc serial,seen,frame,.inverse retired,after,keep,same⟩
  | multiply pc ambient run =>
    subst sc
    obtain ⟨raw,final,out,serial,seen,frame,retired,after,keep,same⟩ :=
      BlsFp12MulStandard.RISCV64.scheduled_full run env place.ram tick small board state agree
    exact ⟨raw,final,out,.multiply pc serial,seen,frame,.scalar retired,after,keep,same⟩
  | @conjugate child s t e pc mapped run =>
    have rights := run.borrowed_accesses perm
    have placement := place.conjugate _ pc
    obtain ⟨raw,serial,seen,frame⟩ := run.restore_call full child small (fun _ => rfl)
    have mapped' : BlsFp12Conjugate.RISCV64.Placed child full := by
      rw [small] at mapped
      refine ⟨?_,?_,mapped.even⟩
      · intro i j h
        have value := mapped.image i j h
        change UInt8.ofBitVec ((view sc full).mem.read8 _) = _ at value
        rwa [view_mem,restricted_read8] at value
      · intro i
        have code := mapped.exec i
        rwa [view_mem,restricted_exec (placement.held.held i)] at code
    obtain ⟨out,scheduled,same⟩ := serial.scheduled env tick mapped' placement.held agree rights
    obtain ⟨final,retired,after,keep⟩ := scheduled.to_sail placement rights board state
    exact ⟨raw,final,out,.conjugate pc serial,seen,frame,.scalar retired,after,keep,same⟩
  | frobenius mapped run =>
    obtain ⟨raw,out,serial,seen,frame,scheduled,same⟩ :=
      BlsFp12Frobenius.RISCV64.Ambient.schedule_full place.protectedCode run env tick mapped small agree
    obtain ⟨final,retired,after,keep⟩ := scheduled.to_sail place.protectedCode place.frob (run.rights perm) board state
    exact ⟨raw,final,out,.frobenius serial,seen,frame,.frobenius retired,after,keep,same⟩
  | power pc run =>
    have placement := place.power _ pc
    obtain ⟨raw,serial,seen,frame⟩ := BlsFp12CyclotomicPow.RISCV64.Ambient.restore placement rfl run small
    obtain ⟨final,out,retired,after,keep,same⟩ :=
      serial.sail placement env tick agree (run.borrowed_accesses perm) board state
    exact ⟨raw,final,out,.power pc serial,seen,frame,.power retired,after,keep,same⟩
  | @append _ _ _ e _ one _ ih jh =>
    obtain ⟨r,mid,tmp,front,seen,left,steps,next,kept,agreement⟩ := ih perm tick small agree board state
    obtain ⟨raw,final,out,back,fin,right,later,after,keep,same⟩ := jh (perm.preserved one.permissions)
      (tick + e.length) seen agreement (board.of_system kept) next
    exact ⟨raw,final,out,.append front back,fin,fun p h => (right p h).trans (left p h),
      .append steps later,after,kept.trans keep,same⟩

end Crypto.BlsFinalExponentiation.RISCV64
