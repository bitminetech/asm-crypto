import Proofs.BlsPairingCheck.RISCVSeedSetup

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.RISCV64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_prefix zero_prefix loop loop_succ loopObservations
  ReadWindow WriteWindow word_copy_grants word_zero_grants)
open Crypto.BlsMiller.RISCV64 (read_window write_window)
open Crypto.BlsMillerLoop.RISCV64 (seed_copy seed_clear)
open Crypto.RISCV64 (Addr)
open Crypto.BlsFp12Conjugate (prefix_valid prefix_subset copied_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem seed_granted {m : Arm64.Memory} {base : Word} {w : Nat → Word} {n : Nat}
    (a : Crypto.RISCV64.Access) (ok : a.permitted m = true) :
    a.permitted (writeWords m base w n) = true := by
  cases a with
  | fetch => simp only [Crypto.RISCV64.Access.permitted,Arm64.Memory.canExec,
      allPerm_eq_of_perm (Crypto.HMACSHA256.ARM64.writeWords_perm m base w n) (·.x)] at *;exact ok
  | read =>
    simp only [Crypto.RISCV64.Access.permitted,Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1,Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ ok.2⟩
  | write =>
    simp only [Crypto.RISCV64.Access.permitted,writeWords_canWrite] at ok ⊢
    exact ok

theorem copy_replay {start s : CPU} (off : Nat) (check : checkFragment Image.riscvInstructions off copyCycle = true) (placed : Placed start s) (total : Nat)
    (perm : ScopedPermissions sc s.mem) (code : CodeFixed l start)
    (win : Within (copiedRegion (s.reg 30) total) l.scratch)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (fits : total ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 total)
    (d : (copiedRegion (s.reg 30) total).Valid) (r : (copiedRegion (s.reg 29) total).Valid)
    (apart : (copiedRegion (s.reg 30) total).Disjoint (copiedRegion (s.reg 29) total))
    (reads : ReadWindow (copiedRegion (s.reg 29) total) s.mem)
    (writes : WriteWindow (copiedRegion (s.reg 30) total) s.mem)
    (n : Nat) (runs : n ≤ total) :
    Path start sc s (nativeEvents (loopObservations BlsFp12CyclotomicPow.RISCV64.copyCycle n s)) (loop BlsFp12CyclotomicPow.RISCV64.copyCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := loop BlsFp12CyclotomicPow.RISCV64.copyCycle n s
    obtain ⟨copy, atPC⟩ := copy_prefix s total fits d r apart cnt n (by omega)
    have stays : mid.pc = start.pc + BitVec.ofNat 64 off := by
      rw [atPC, if_neg (by omega), pc]
    have keeps : Keeps l (stack start).full (memory s) (memory mid) := by
      intro p no
      have far : ¬(copiedRegion (s.reg 30) n).Contains p := fun hit =>
        no (.inl (win p (prefix_subset (by omega : n ≤ total) hit)))
      change mid.mem.cells p = s.mem.cells p
      rw [copy.memory]
      exact copied_outside _ _ _ _ (prefix_valid (by omega : n ≤ total) d) p far
    have ready := placed.keep code earlier.permissions keeps
    have srcEq : mid.reg 29#5 = (copiedRegion (s.reg 29) total).base + BitVec.ofNat 64 (8 * n) := copy.source
    have dstEq : mid.reg 30#5 = (copiedRegion (s.reg 30) total).base + BitVec.ofNat 64 (8 * n) := copy.target
    have rd : (Crypto.RISCV64.Access.read (mid.reg 29#5) .double).permitted mid.mem = true := by
      rw [srcEq]
      rw [copy.memory]
      exact seed_granted _ (reads _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have wr : (Crypto.RISCV64.Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [dstEq]
      rw [copy.memory]
      exact seed_granted _ (writes _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have grants : DataGrants copyCycle mid := word_copy_grants mid rd wr
    have after := fragment_exact ready (perm.preserved earlier.permissions) check stays grants
    rw [loop_succ,loopObservations,nativeEvents,List.map_append]
    exact earlier.append after


theorem zero_replay {start s : CPU} (off : Nat) (check : checkFragment Image.riscvInstructions off zeroCycle = true) (placed : Placed start s) (total : Nat)
    (perm : ScopedPermissions sc s.mem) (code : CodeFixed l start)
    (win : Within (copiedRegion (s.reg 30) total) l.scratch)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (fits : total ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 total)
    (d : (copiedRegion (s.reg 30) total).Valid)
    (writes : WriteWindow (copiedRegion (s.reg 30) total) s.mem) (n : Nat) (runs : n ≤ total) :
    Path start sc s (nativeEvents (loopObservations BlsFp12CyclotomicPow.RISCV64.zeroCycle n s)) (loop BlsFp12CyclotomicPow.RISCV64.zeroCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := loop BlsFp12CyclotomicPow.RISCV64.zeroCycle n s
    obtain ⟨zero, atPC⟩ := zero_prefix s total fits cnt n (by omega)
    have stays : mid.pc = start.pc + BitVec.ofNat 64 off := by rw [atPC, if_neg (by omega), pc]
    have keeps : Keeps l (stack start).full (memory s) (memory mid) := by
      intro p no
      have far : ¬(copiedRegion (s.reg 30) n).Contains p := fun hit =>
        no (.inl (win p (prefix_subset (by omega : n ≤ total) hit)))
      change mid.mem.cells p = s.mem.cells p
      rw [zero.memory]
      exact writeWords_outside _ _ _ _ p (caller_outside_delta _
        (prefix_valid (by omega : n ≤ total) d) p far)
    have ready := placed.keep code earlier.permissions keeps
    have dstEq : mid.reg 30#5 = (copiedRegion (s.reg 30) total).base + BitVec.ofNat 64 (8 * n) := zero.target
    have wr : (Crypto.RISCV64.Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [dstEq]
      rw [zero.memory]
      exact seed_granted _ (writes _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have grants : DataGrants zeroCycle mid := word_zero_grants mid wr
    have after := fragment_exact ready (perm.preserved earlier.permissions) check stays grants
    rw [loop_succ,loopObservations,nativeEvents,List.map_append]
    exact earlier.append after

#print axioms seed_granted
#print axioms copy_replay
#print axioms zero_replay

end Crypto.BlsPairingCheck.RISCV64
