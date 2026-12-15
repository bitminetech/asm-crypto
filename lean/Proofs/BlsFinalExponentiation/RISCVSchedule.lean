import Proofs.BlsFinalExponentiation.RISCVPath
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

structure Placement (start : CPU) (sc : BorrowScope) where
  wrapper : RAMWindow start.pc (byteLength riscvInstructions + 2)
  held : ∀ i < byteLength riscvInstructions + 2, sc.protected (start.pc + BitVec.ofNat 64 i)
  ram : ∀ p, sc.protected p → RAMWindow p 1
  frob : BlsFp12Frobenius.RISCV64.SailPlacement (frobeniusAnchor start).pc sc
  protectedCode : BlsFp12Frobenius.RISCV64.CodeBorrow (frobeniusAnchor start).pc sc
  conjugate : ∀ child : CPU, child.pc = (conjugateAnchor start).pc → BlsFp12Conjugate.RISCV64.SailPlacement child sc
  power : ∀ child : CPU, child.pc = (powerAnchor start).pc → BlsFp12CyclotomicPow.RISCV64.Placement child sc

inductive SailPath {sc : BorrowScope} (env : MemorySchedule sc.protected) :
    Nat → Crypto.RISCV64.SailPort.Machine → CPU → List (List Observation) → Crypto.RISCV64.SailPort.Machine → CPU → Prop where
  | nil (tick : Nat) (m : Crypto.RISCV64.SailPort.Machine) (s : CPU) : SailPath env tick m s [] m s
  | scalar {tick m n s t e} (run : SailRun env tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | inverse {tick m n s t e base} (run : BlsFp12Inverse.RISCV64.SailPath env base tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | multiply {tick m n s t e base} (run : BlsFp12MulStandard.RISCV64.SailPath env base tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | power {tick m n s t e child} (run : BlsFp12CyclotomicPow.RISCV64.SailPath child env tick m s e n t) :
      SailPath env tick m s (nativeEvents e) n t
  | frobenius {tick m n s t e} (run : BlsFp12Frobenius.RISCV64.SailPath env tick m s e n t) :
      SailPath env tick m s e n t
  | append {tick m n k s u t e f} (first : SailPath env tick m s e n u)
      (last : SailPath env (tick + e.length) n u f k t) : SailPath env tick m s (e ++ f) k t

variable {sc : BorrowScope} {start s t current : CPU} {events : List (List Observation)}

theorem Path.sail (path : Path start sc s events t) (place : Placement start sc)
    (perm : ScopedPermissions sc s.mem) (env : MemorySchedule sc.protected) (tick : Nat)
    (agree : BorrowAgreement sc.protected s current)
    {m : Crypto.RISCV64.SailPort.Machine} (board : ScalarBoard m) (view : StateAgrees m current) :
    ∃ final out, SailPath env tick m current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement sc.protected t out := by
  induction path generalizing tick current m with
  | nil => exact ⟨m,current,.nil _ _ _,view,fun _ _ => rfl,agree⟩
  | wrapper loaded exec run =>
    have rights := run.borrowed_accesses perm
    obtain ⟨out,scheduled,same⟩ := run.scheduled env tick agree
      (fun e he a ha => within_scope (rights e he a ha)) (fun j h => place.held j (by omega))
    have code : ScheduledCode env riscvInstructions start.pc current := by
      refine ⟨?_,⟨place.wrapper,?_,wrapper_sail.packed⟩,fun j h => place.held j (by omega),?_⟩
      · intro j h
        have equal := agree.memory _ (place.held j (by omega))
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ equal.symm)).trans (loaded j h)
      · have equal (j : Nat) (fits : j < byteLength riscvInstructions + 2) := agree.memory _ (place.held j fits)
        exact (canExec_cells_eq _ _ _ _ equal).symm.trans exec
      · intro k cpu old
        have equal (j : Nat) (fits : j < byteLength riscvInstructions + 2) :=
          env.preserves k cpu _ (place.held j fits)
        exact (canExec_cells_eq _ _ _ _ equal).symm.trans old
    obtain ⟨final,retired,after,keep⟩ := scheduled.to_sail wrapper_sail code place.ram rights board view
    exact ⟨final,out,.scalar retired,after,keep,same⟩
  | inverse _ ambient run =>
    subst sc
    obtain ⟨final,out,retired,after,keep,same⟩ := run.scheduled env place.ram tick board view agree
    exact ⟨final,out,.inverse retired,after,keep,same⟩
  | multiply _ ambient run =>
    subst sc
    obtain ⟨final,out,retired,after,keep,same⟩ := run.scheduled env place.ram tick board view agree
    exact ⟨final,out,.multiply retired,after,keep,same⟩
  | conjugate pc mapped run =>
    have rights := run.borrowed_accesses perm
    have placement := place.conjugate _ pc
    obtain ⟨out,scheduled,same⟩ := run.scheduled env tick mapped placement.held agree rights
    obtain ⟨final,retired,after,keep⟩ := scheduled.to_sail placement rights board view
    exact ⟨final,out,.scalar retired,after,keep,same⟩
  | frobenius mapped run =>
    obtain ⟨out,scheduled,same⟩ := run.scheduled place.protectedCode env tick mapped perm agree
    obtain ⟨final,retired,after,keep⟩ := scheduled.to_sail place.protectedCode place.frob (run.rights perm) board view
    exact ⟨final,out,.frobenius retired,after,keep,same⟩
  | power pc run =>
    obtain ⟨final,out,retired,after,keep,same⟩ :=
      run.sail (place.power _ pc) env tick agree (run.borrowed_accesses perm) board view
    exact ⟨final,out,.power retired,after,keep,same⟩
  | @append _ _ _ e _ one _ ih jh =>
    obtain ⟨mid,tmp,front,next,kept,agreement⟩ := ih perm tick agree board view
    obtain ⟨final,out,back,after,keep,same⟩ := jh (perm.preserved one.permissions)
      (tick + e.length) agreement (board.of_system kept) next
    exact ⟨final,out,.append front back,after,kept.trans keep,same⟩

end Crypto.BlsFinalExponentiation.RISCV64
