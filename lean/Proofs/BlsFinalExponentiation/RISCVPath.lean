import Proofs.BlsFinalExponentiation.RISCVLinked
import Proofs.BlsFp12CyclotomicPow.RISCVAmbient
import Proofs.BlsFinalExponentiation.RISCVDispatch
import Proofs.BlsFp12Frobenius.RISCVAmbient
import Proofs.BlsFp12Inverse.RISCVAmbient
import Proofs.BlsFp12MulStandard.RISCVAmbient

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents nativeRights)
open Crypto.BlsFp2Inverse.RISCV64 (segment_permissions)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded)
open Crypto.Keccak256 (byteLength)

private theorem fp2_perm {base : Addr} {c : BlsFp2Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | empty => rfl
  | segment _ _ path => exact segment_permissions path p
  | inverse _ _ path => exact BlsFpInverse.RISCV64.Standard.native_permissions path p
  | append _ _ ih jh => exact jh.trans ih

private theorem fp6_perm {base : Addr} {c : BlsFp6Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp6Inverse.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ _ path => exact segment_permissions path p
  | inverse _ _ _ _ path => exact fp2_perm path p
  | append _ _ ih jh => exact jh.trans ih

private theorem inverse_perm {base : Addr} {c : BlsFp12Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp12Inverse.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ _ path => exact segment_permissions path p
  | inverse _ _ _ _ path => exact fp6_perm path p
  | append _ _ ih jh => exact jh.trans ih

private theorem multiply_perm {base : Addr} {c : BlsFp12MulStandard.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp12MulStandard.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ path => exact segment_permissions path p
  | append _ _ ih jh => exact jh.trans ih

private theorem conjugate_perm {start s t : CPU} {events}
    (run : BlsFp12Conjugate.RISCV64.Path start s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ path _ ih => exact ih.trans (segment_permissions path p)

inductive Path (start : CPU) (sc : BorrowScope) : CPU → List (List Observation) → CPU → Prop where
  | nil (s : CPU) : Path start sc s [] s
  | wrapper {s t : CPU} {e}
      (code : Loaded riscvInstructions start.pc s.mem)
      (exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true)
      (run : Replay riscvInstructions start.pc s e t) : Path start sc s (nativeEvents e) t
  | inverse {base : Addr} {c : BlsFp12Inverse.RISCV64.Invocation base} {s t : CPU} {e}
      (pc : c.cpu.pc = (inverseAnchor start).pc) (ambient : c.ambient = sc)
      (run : BlsFp12Inverse.RISCV64.Native c s e t) : Path start sc s (nativeEvents e) t
  | multiply {base : Addr} {c : BlsFp12MulStandard.RISCV64.Invocation base} {s t : CPU} {e}
      (pc : c.cpu.pc = (multiplyAnchor start).pc) (ambient : c.ambient = sc)
      (run : BlsFp12MulStandard.RISCV64.Native c s e t) : Path start sc s (nativeEvents e) t
  | conjugate {child s t : CPU} {e}
      (pc : child.pc = (conjugateAnchor start).pc) (mapped : BlsFp12Conjugate.RISCV64.Placed child s)
      (run : BlsFp12Conjugate.RISCV64.Path child s e t) : Path start sc s (nativeEvents e) t
  | frobenius {s t : CPU} {e}
      (mapped : BlsFp12Frobenius.RISCV64.Images (frobeniusAnchor start).pc s.mem)
      (run : BlsFp12Frobenius.RISCV64.Path (frobeniusAnchor start).pc s e t) : Path start sc s e t
  | power {child s t : CPU} {e}
      (pc : child.pc = (powerAnchor start).pc)
      (run : BlsFp12CyclotomicPow.RISCV64.Path child s e t) : Path start sc s (nativeEvents e) t
  | append {s mid t : CPU} {e f} (first : Path start sc s e mid) (last : Path start sc mid f t) :
      Path start sc s (e ++ f) t

variable {start s t : CPU} {sc : BorrowScope} {events : List (List Observation)}

theorem Path.permissions (path : Path start sc s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | wrapper _ _ run => exact segment_permissions run p
  | inverse _ _ run => exact inverse_perm run p
  | multiply _ _ run => exact multiply_perm run p
  | conjugate _ _ run => exact conjugate_perm run p
  | frobenius _ run => exact run.permissions p
  | power _ run => exact run.permissions p
  | append _ _ ih jh => exact jh.trans ih

theorem Path.rights (path : Path start sc s events t) (permission : ScopedPermissions sc s.mem) :
    ∀ e ∈ events, ∀ o ∈ e, CallAccess sc o.event := by
  induction path with
  | nil => simp
  | wrapper _ _ run => exact nativeRights (run.borrowed_accesses permission)
  | inverse _ ambient run => exact nativeRights (ambient ▸ run.borrowed)
  | multiply _ ambient run => exact nativeRights (ambient ▸ run.borrowed)
  | conjugate _ _ run => exact nativeRights (run.borrowed_accesses permission)
  | frobenius _ run => exact run.rights permission
  | power _ run => exact nativeRights (run.borrowed_accesses permission)
  | append first _ ih jh =>
    intro e he
    exact (List.mem_append.mp he).elim (ih permission e) (jh (permission.preserved first.permissions) e)

end Crypto.BlsFinalExponentiation.RISCV64
