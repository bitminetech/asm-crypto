import Proofs.BlsMillerLoop.RISCVSeedBlocks

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loop_succ loopObservations
  WriteWindow word_zero_grants zero_prefix)
open Crypto.BlsMiller.RISCV64 (read_window write_window)
open Crypto.BlsMiller (Allows)

theorem seed_cycles :
    checkFragment 48 copyCycle = true ∧ checkFragment 84 copyCycle = true ∧
    checkFragment 108 zeroCycle = true ∧ checkFragment 146 copyCycle = true ∧
    checkFragment 172 zeroCycle = true := by decide +kernel

theorem zero_replay {start s : CPU} (off : Nat) (check : checkFragment off zeroCycle = true) (placed : Placed start s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (total : Nat) (fits : total ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 total)
    (writes : WriteWindow (copiedRegion (s.reg 30) total) s.mem) (n : Nat) (runs : n ≤ total) :
    LinkedReplay start.pc s (loopObservations zeroCycle n s) (loop zeroCycle n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (by omega)
    let mid := loop zeroCycle n s
    obtain ⟨zero, atPC⟩ := zero_prefix s total fits cnt n (by omega)
    have stays : mid.pc = start.pc + BitVec.ofNat 64 off := by rw [atPC, if_neg (by omega), pc]
    have ready := earlier.keeps_placement placed
    have dstEq : mid.reg 30#5 = (copiedRegion (s.reg 30) total).base + BitVec.ofNat 64 (8 * n) := zero.target
    have wr : (Crypto.RISCV64.Access.write (mid.reg 30#5) .double).permitted mid.mem = true := by
      rw [dstEq]
      exact earlier.granted _ (writes _ (by omega) (by change 8 * n + 8 ≤ 8 * total; omega))
    have after := replay_observations (fragment_ready check stays ready (word_zero_grants mid wr)) ready
    rw [loop_succ]
    exact earlier.append after


theorem copy_run {start s : CPU} (off : Nat) (check : checkFragment off copyCycle = true)
    (placed : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (n : Nat) (size : n ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 n)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (s.reg 30) (s.reg 29) n)
    (src : (s.reg 29).toNat % 8 = 0) (dst : (s.reg 30).toNat % 8 = 0) :
    LinkedReplay start.pc s (loopObservations copyCycle n s) (loop copyCycle n s) :=
  copy_replay off check placed pc n size cnt a.dest a.source a.apart
    (read_window a.source src a.reads) (write_window a.dest dst a.writes) n (Nat.le_refl _)

theorem zero_run {start s : CPU} (off : Nat) (check : checkFragment off zeroCycle = true)
    (placed : Placed start s) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (n : Nat) (size : n ≤ 72) (cnt : s.reg 7 = BitVec.ofNat 64 n)
    (v : (copiedRegion (s.reg 30) n).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (s.reg 30) n))
    (dst : (s.reg 30).toNat % 8 = 0) :
    LinkedReplay start.pc s (loopObservations zeroCycle n s) (loop zeroCycle n s) :=
  zero_replay off check placed pc n size cnt (write_window v dst wr) n (Nat.le_refl _)

#print axioms seed_cycles
#print axioms zero_replay
#print axioms copy_run
#print axioms zero_run

end Crypto.BlsMillerLoop.RISCV64
