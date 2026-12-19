import Proofs.BlsPairingCheck.RISCVPath
import Proofs.BlsFinalExponentiation.RISCVPreserve
import Proofs.BlsG1Affine.RISCVInverseStage
import Proofs.BlsMillerLoop.RISCVActive

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp2Inverse.RISCV64 (permitted_after segment_permissions)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

private theorem fp2_perm {base : Addr} {c : BlsFp2Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | empty => rfl
  | segment _ _ path => exact segment_permissions path p
  | inverse _ _ path => exact BlsFpInverse.RISCV64.Standard.native_permissions path p
  | append _ _ ih jh => exact jh.trans ih

private theorem g2_perm {base : Addr} {c : BlsG2Affine.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsG2Affine.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ _ path => exact segment_permissions path p
  | inverse _ _ _ _ path => exact fp2_perm path p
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

private theorem fp2_access {base : Addr} {c : BlsFp2Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp2Inverse.RISCV64.Native c s events t)
    (a : Crypto.RISCV64.Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | empty => exact h
  | segment _ _ path => exact permitted_after path a h
  | inverse _ _ path => exact BlsFpInverse.RISCV64.Standard.native_preserves_access path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem g2_access {base : Addr} {c : BlsG2Affine.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsG2Affine.RISCV64.Native c s events t)
    (a : Crypto.RISCV64.Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ _ path => exact permitted_after path a h
  | inverse _ _ _ _ path => exact fp2_access path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem multiply_access {base : Addr} {c : BlsFp12MulStandard.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp12MulStandard.RISCV64.Native c s events t)
    (a : Crypto.RISCV64.Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ path => exact permitted_after path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem conjugate_access {start s t : CPU} {events}
    (run : BlsFp12Conjugate.RISCV64.Path start s events t)
    (a : Crypto.RISCV64.Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ path _ ih => exact ih (permitted_after path a h)



private theorem g1_perm {base : Addr} {c : BlsG1Affine.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsG1Affine.RISCV64.Native c s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ _ path => exact segment_permissions path p
  | inverse _ _ _ _ path => exact BlsFpInverse.RISCV64.Standard.native_permissions path p
  | multiply _ _ path => exact BlsG1Affine.RISCV64.replay_perm path p
  | append _ _ ih jh => exact jh.trans ih

private theorem g1_read {base : Addr} {c : BlsG1Affine.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsG1Affine.RISCV64.Native c s events t) (p : Addr) (h : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  induction run with
  | nil => exact h
  | segment _ _ path =>
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      permitted_after path (.read p .byte) (by simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | inverse _ _ _ _ path =>
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      BlsFpInverse.RISCV64.Standard.native_preserves_access path (.read p .byte)
        (by simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | multiply _ _ path => exact BlsG1Affine.RISCV64.replay_read path p 1 h
  | append _ _ ih jh => exact jh (ih h)

variable {start s t : CPU} {a : BorrowScope} {events : Trace}

theorem Path.permissions (path : Path start a s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | wrapper _ _ _ run => exact segment_permissions run p
  | g1 _ _ run => exact g1_perm run p
  | g2 _ _ run => exact g2_perm run p
  | mul _ _ run => exact multiply_perm run p
  | conj _ _ _ run => exact conjugate_perm run p
  | miller _ _ _ run => exact run.permissions p
  | final _ _ run => exact run.permissions p
  | append _ _ ih jh => exact jh.trans ih

theorem Path.read (path : Path start a s events t) (p : Addr) (h : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  induction path with
  | nil => exact h
  | append _ _ ih jh => exact jh (ih h)
  | g1 _ _ run => exact g1_read run p h
  | miller _ _ _ run => exact BlsMillerLoop.RISCV64.keep_read run p h
  | final _ _ run => exact run.read p h
  | wrapper _ _ _ run =>
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      permitted_after run (.read p .byte) (by simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | g2 _ _ run =>
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      g2_access run (.read p .byte) (by simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | mul _ _ run =>
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      multiply_access run (.read p .byte) (by simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | conj _ _ _ run =>
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      conjugate_access run (.read p .byte) (by simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)

theorem Path.write (path : Path start a s events t) (p : Addr) (h : s.mem.canWrite p 1 = true) :
    t.mem.canWrite p 1 = true := by
  simpa only [Arm64.Memory.canWrite,allPerm_eq_of_perm path.permissions] using h

#print axioms Path.permissions
#print axioms Path.read
#print axioms Path.write

end Crypto.BlsPairingCheck.RISCV64
