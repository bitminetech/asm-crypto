import Proofs.KzgFrPow.RISCVRoundGrants

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion resultRegion)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

theorem output_inside (site : ProductSite) {s : CPU} (valid : (roundStack s).Valid)
    (p : Addr) (inOutput : (outputArea site s).Contains p) : (roundStack s).Contains p := by
  cases site
  · exact regionSlice_inside _ 144 32 valid (by change 176 ≤ 176; decide) p inOutput
  · exact regionSlice_inside _ 80 32 valid (by change 112 ≤ 176; decide) p inOutput

theorem read_outside_round {s t : CPU} (frame : ∀ p, ¬(roundStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (target : Region) (valid : target.Valid) (apart : (roundStack s).Disjoint target)
    (off : Nat) (fits : off + 8 ≤ target.bytes) :
    t.mem.read64 (target.base + BitVec.ofNat 64 off) = s.mem.read64 (target.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have seen := caller_region_contains_offset target valid (off + i.val) (by have := i.isLt; omega)
  exact frame _ (fun h => apart _ ⟨h, seen⟩)

theorem RoundProductResult.outside_round {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (valid : (roundStack s).Valid) (p : Addr) (outside : ¬(roundStack s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have areas := site.areas pc
  apply ran.frame
  · rw [areas.scratch]
    exact fun h => outside (regionSlice_inside _ 0 80 valid (by change 80 ≤ 176; decide) p h)
  · rw [areas.output]
    exact fun h => outside (output_inside site valid p h)

theorem RoundProductResult.read_outside {site : ProductSite} {base : Addr} {s t : CPU} {a b : Fr}
    (ran : RoundProductResult site base s t a b) (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (known : (roundStack s).Valid) (target : Region) (valid : target.Valid)
    (apart : (roundStack s).Disjoint target) (off : Nat) (fits : off + 8 ≤ target.bytes) :
    t.mem.read64 (target.base + BitVec.ofNat 64 off) = s.mem.read64 (target.base + BitVec.ofNat 64 off) := by
  exact read_outside_round (ran.outside_round pc known) target valid apart off fits

theorem RoundMemory.after_path {base : Addr} {s t : CPU} {events : List (List Access)}
    (before : RoundMemory base s) (path : LinkedReplay base s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (frame : ∀ p, ¬(roundStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (acc : (readLimbs t.mem (accumulator t)).value < modulus)
    (copy : (readLimbs t.mem (copyAddress t)).value < modulus) : RoundMemory base t := by
  have permissions := path.keeps_permissions
  have sameStack : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 80#64, 176⟩ : Region)) stack
  have read (p : Addr) (given : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
    have byte (m : Arm64.Memory) : (Access.read p .byte).permitted m = m.canRead p 1 := by
      simp [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one]
    have stable := path.keeps_access (.read p .byte) (by rwa [byte])
    rwa [byte] at stable
  have write (p : Addr) : t.mem.canWrite p 1 = s.mem.canWrite p 1 := by
    unfold Arm64.Memory.canWrite
    exact Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm permissions (fun p => p.w && !p.x) p 1
  have same (off : Nat) (fits : off + 8 ≤ 40) := read_outside_round frame (modulusArea base)
    before.pool before.poolSeparate off fits
  refine ⟨sameStack.symm ▸ before.frame, ?_, ?_, ?_, before.pool, before.poolAligned, sameStack.symm ▸ before.poolSeparate,
    fun p h => read p (before.poolRead p h), ?_, ?_, ?_, ?_⟩
  · rw [stack]
    exact before.aligned
  · intro p h
    exact read p (before.stackRead p (sameStack ▸ h))
  · intro p h
    rw [write]
    exact before.stackWrite p (sameStack ▸ h)
  · have low : t.mem.read64 (modulusArea base).base = s.mem.read64 (modulusArea base).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same 0 (by decide)
    simpa only [readLimbs, low, same 8 (by decide), same 16 (by decide), same 24 (by decide)] using before.modulusMatches
  · exact (same 32 (by decide)).trans before.inverseMatches
  · exact acc
  · exact copy

end Crypto.Kzg.FrPow.RISCV64
