import Proofs.BlsFinalExponentiation.RISCVTables
import Proofs.BlsFinalExponentiation.RISCVEntries

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp2Inverse.RISCV64 (permitted_after)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

private theorem fp2_access {base : Addr} {c : BlsFp2Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp2Inverse.RISCV64.Native c s events t)
    (a : Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | empty => exact h
  | segment _ _ path => exact permitted_after path a h
  | inverse _ _ path => exact BlsFpInverse.RISCV64.Standard.native_preserves_access path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem fp6_access {base : Addr} {c : BlsFp6Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp6Inverse.RISCV64.Native c s events t)
    (a : Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ _ path => exact permitted_after path a h
  | inverse _ _ _ _ path => exact fp2_access path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem inverse_access {base : Addr} {c : BlsFp12Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp12Inverse.RISCV64.Native c s events t)
    (a : Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ _ path => exact permitted_after path a h
  | inverse _ _ _ _ path => exact fp6_access path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem multiply_access {base : Addr} {c : BlsFp12MulStandard.RISCV64.Invocation base} {s t : CPU} {events}
    (run : BlsFp12MulStandard.RISCV64.Native c s events t)
    (a : Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ path => exact permitted_after path a h
  | append _ _ ih jh => exact jh (ih h)

private theorem conjugate_access {start s t : CPU} {events}
    (run : BlsFp12Conjugate.RISCV64.Path start s events t)
    (a : Access) (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact h
  | segment _ path _ ih => exact ih (permitted_after path a h)


variable {start s t u : CPU} {a : BorrowScope} {l : Layout} {events : List (List Observation)}

theorem Path.read (path : Path start a s events t) (p : Addr) (h : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  induction path with
  | nil => exact h
  | append _ _ ih jh => exact jh (ih h)
  | frobenius _ run => exact run.keeps_read p 1 h
  | wrapper _ _ run =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      permitted_after run (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | inverse _ _ run =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      inverse_access run (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | multiply _ _ run =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      multiply_access run (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | conjugate _ _ run =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      conjugate_access run (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)
  | power _ run =>
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      BlsFp12CyclotomicPow.RISCV64.Path.granted run (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h)

theorem Placed.keep {m n : Arm64.Memory} (h : Placed start n)
    (same : ∀ p, Text start p → m.cells p = n.cells p) (perm : ∀ p, m.perm p = n.perm p) :
    Placed start m := by
  have read {b cs} (code : Linked start b cs) (j : Nat) (hj : j < byteLength cs + 2) :
      m.read8 (b + BitVec.ofNat 64 j) = n.read8 (b + BitVec.ofNat 64 j) :=
    read8_of_cell _ (same _ ⟨_,_,code,caller_region_contains_offset _ (h.valid code) j hj⟩)
  refine ⟨?_,h.valid,h.even,?_,?_,?_,?_⟩
  · intro b cs code j hj
    exact (congrArg UInt8.ofBitVec (read code j (by omega))).trans (h.loaded code j hj)
  · intro b cs code
    have c := h.place code
    exact ⟨c.window,(allPerm_eq_of_perm perm (·.x) _ _).trans c.executable,c.packed⟩
  · intro cpu pc r j hj
    have bound : (BlsFp12Inverse.RISCV64.fetchSuffix r).size ≤ 2 := by cases r <;> decide
    exact (read (.inverse pc (BlsFp12Inverse.RISCV64.fetchImage r)) (byteLength (BlsFp12Inverse.RISCV64.fetchImage r).bytes + j)
      (Nat.add_lt_add_left (lt_of_lt_of_le hj bound) _)).trans (h.inverseTail cpu pc r j hj)
  · intro cpu pc r j hj
    have bound : (BlsFp12MulStandard.RISCV64.fetchSuffix r).size ≤ 2 := by cases r <;> decide
    exact (read (.multiply pc (BlsFp12MulStandard.RISCV64.fetchImage r)) (byteLength (BlsFp12MulStandard.RISCV64.fetchImage r).bytes + j)
      (Nat.add_lt_add_left (lt_of_lt_of_le hj bound) _)).trans (h.multiplyTail cpu pc r j hj)
  · intro cpu pc r j hj
    have bound : (BlsFp12MulStandard.RISCV64.fetchSuffix r).size ≤ 2 := by cases r <;> decide
    exact (read (.power pc (.multiply (BlsFp12MulStandard.RISCV64.fetchImage r))) (byteLength (BlsFp12MulStandard.RISCV64.fetchImage r).bytes + j)
      (Nat.add_lt_add_left (lt_of_lt_of_le hj bound) _)).trans (h.powerTail cpu pc r j hj)

structure Frame (l : Layout) (s t : CPU) : Prop where
  platform : Platform s t
  cells : ∀ p, ¬Writable l p → t.mem.cells p = s.mem.cells p

theorem Frame.trans (x : Frame l s t) (y : Frame l t u) : Frame l s u :=
  ⟨fun r hr => (y.platform r hr).trans (x.platform r hr),
    fun p away => (y.cells p away).trans (x.cells p away)⟩

theorem Resources.advance (r : Resources start a l s) (path : Path start a s events t)
    (kept : Frame l s t) : Resources start a l t := by
  refine ⟨r.placed.keep (fun p hit => kept.cells p (fun w => (r.write p w).2.2 hit)) path.permissions,
    r.valid,r.table,r.slots,r.stack,r.data.keep (fun p hit => kept.cells p (fun w => (r.write p w).2.1 hit)),
    fun p hit => ⟨path.read p (r.tables p hit).1,(r.tables p hit).2⟩,
    fun i p hit => path.read p (r.inputs i p hit),fun p hit => path.read p (r.area p hit),?_,
    r.cover,r.permissions.preserved path.permissions⟩
  intro p w
  exact ⟨(allPerm_eq_of_perm path.permissions (fun p => p.w && !p.x) p 1).trans (r.write p w).1,
    (r.write p w).2⟩

end Crypto.BlsFinalExponentiation.RISCV64
