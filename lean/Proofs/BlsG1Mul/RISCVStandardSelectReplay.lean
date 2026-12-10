import Proofs.BlsG1Mul.RISCVStandardSelectMemory

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.RISCV64.Linked (Replay fragment_replay)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem select_grants (s : CPU)
    (left : (Access.read (s.reg 28#5) .double).permitted s.mem = true)
    (right : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 28#5) .double).permitted s.mem = true) :
    DataGrants selectRound s := by
  simpa (config := {decide := true}) [select_exact, DataGrants, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, left, right, write] using
    And.intro left (And.intro right write)

def selectTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => selectTrace s n ++ observations selectRound (selectPrefix s n)

theorem select_prefix_replay (entry s : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + 144#64)
    (count : s.reg 30#5 = 18#64)
    (rights : ∀ i < 18,
      (Access.read (s.reg 28#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 28#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ 18) :
    Replay (imagesAt entry) s (selectTrace s n) (selectPrefix s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let mid := selectPrefix s n
    have path := ih (by omega)
    have p := prefix_registers s count n (by omega)
    have start : mid.pc = (imagesAt entry).address .main + 144#64 := by
      change mid.pc = entry.pc + 144#64
      rw [p.pc, if_pos (by omega : n < 18), BitVec.add_zero, pc]
    have allowed := rights n (by omega)
    have left : (Access.read (mid.reg 28#5) .double).permitted mid.mem = true := by
      rw [p.dest]
      exact path.keeps_access _ allowed.1
    have right : (Access.read (mid.reg 29#5) .double).permitted mid.mem = true := by
      rw [p.source]
      exact path.keeps_access _ allowed.2.1
    have write : (Access.write (mid.reg 28#5) .double).permitted mid.mem = true := by
      rw [p.dest]
      exact path.keeps_access _ allowed.2.2
    have step := fragment_replay (checked_blocks entry).2.2.2.2.2.2.1 start
      (path.keeps_code loaded) (path.keeps_exec executable) (select_grants mid left right write)
    exact path.append step

theorem selector_rights (s : CPU)
    (dv : (dstRegion s).Valid) (sv : (srcRegion s).Valid)
    (dr : ∀ p, (dstRegion s).Contains p → s.mem.canRead p 1 = true)
    (dw : ∀ p, (dstRegion s).Contains p → s.mem.canWrite p 1 = true)
    (sr : ∀ p, (srcRegion s).Contains p → s.mem.canRead p 1 = true)
    (da : (s.reg 28#5).toNat % 8 = 0) (sa : (s.reg 29#5).toNat % 8 = 0) :
    ∀ i < 18,
      (Access.read (s.reg 28#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
      (Access.write (s.reg 28#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true := by
  intro i hi
  have fit : 8 * i + 8 ≤ 144 := by omega
  have r1 := Crypto.ARM64.Imported.caller_region_read s.mem (dstRegion s) dv dr (8 * i) 8 fit
  have r2 := Crypto.ARM64.Imported.caller_region_read s.mem (srcRegion s) sv sr (8 * i) 8 fit
  have w1 := Crypto.ARM64.Imported.caller_region_write s.mem (dstRegion s) dv dw (8 * i) 8 fit
  have aligned : (BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    omega
  have a1 := Crypto.Poly1305.RISCV64.aligned_add _ _ da aligned
  have a2 := Crypto.Poly1305.RISCV64.aligned_add _ _ sa aligned
  exact ⟨by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, dstRegion, a1, da] using r1,
    by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, srcRegion, a2, sa] using r2,
    by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, dstRegion, a1, da] using w1⟩

#print axioms selector_rights
#print axioms select_prefix_replay
#print axioms select_grants
end Crypto.BlsG1Mul.Standard.RISCV64
