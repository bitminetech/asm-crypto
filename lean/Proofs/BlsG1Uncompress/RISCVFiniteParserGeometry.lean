import Proofs.BlsG1Uncompress.RISCVImageFrame
import Proofs.BlsG1Uncompress.RISCVFiniteParserReplay
import Proofs.BlsFpFromBytes.RISCVStandardInvocation

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpFromBytes.StandardRISCV64 (inputRegion outputRegion stackRegion)

attribute [local irreducible] finiteParserEntered finiteParserSetup finitePrepared
  Crypto.BlsFp2Sgn0.RISCV64.execute Crypto.BlsFp12Conjugate.RISCV64.runCopy

theorem finite_parser_regions (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (room : 240 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (inputRegion (finiteParserEntered base s)).Valid ∧
    (outputRegion (finiteParserEntered base s)).Valid ∧
    (stackRegion (finiteParserEntered base s)).Valid ∧
    (stackRegion (finiteParserEntered base s)).Disjoint (inputRegion (finiteParserEntered base s)) ∧
    (outputRegion (finiteParserEntered base s)).Disjoint (inputRegion (finiteParserEntered base s)) ∧
    (stackRegion (finiteParserEntered base s)).Disjoint (outputRegion (finiteParserEntered base s)) := by
  have regs := finite_parser_registers base s access
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have sub : (s.reg 2#5 - 240#64).toNat = (s.reg 2#5).toNat - 240 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 240 room
  simp only [inputRegion, outputRegion, stackRegion, regs.1, regs.2.1, regs.2.2.1,
    Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Disjoint, Crypto.Baseline.Region.Contains,
    add, sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem finite_parser_alignments (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (aligned : (s.reg 2#5).toNat % 16 = 0) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    ((finiteParserEntered base s).reg 2#5).toNat % 16 = 0 ∧
    (inputRegion (finiteParserEntered base s)).base.toNat % 8 = 0 ∧
    (outputRegion (finiteParserEntered base s)).base.toNat % 8 = 0 := by
  have regs := finite_parser_registers base s access
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  simp only [inputRegion, outputRegion, regs.1, regs.2.1, regs.2.2.1, add]
  constructor <;> omega


def finiteParserWorking (s : CPU) : Crypto.Baseline.Region := ⟨s.reg 2#5 - 240#64, 432⟩

theorem finite_parser_working (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (room : 240 ≤ (s.reg 2#5).toNat) (upper : (s.reg 2#5).toNat + 192 ≤ 2^64) :
    (finiteParserWorking s).Valid ∧
    (∀ p, (inputRegion (finiteParserEntered base s)).Contains p → (finiteParserWorking s).Contains p) ∧
    (∀ p, (outputRegion (finiteParserEntered base s)).Contains p → (finiteParserWorking s).Contains p) ∧
    (∀ p, (stackRegion (finiteParserEntered base s)).Contains p → (finiteParserWorking s).Contains p) := by
  have regs := finite_parser_registers base s access
  have add : (s.reg 2#5 + 144#64).toNat = (s.reg 2#5).toNat + 144 := by
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have sub : (s.reg 2#5 - 240#64).toNat = (s.reg 2#5).toNat - 240 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 240 room
  simp only [finiteParserWorking, inputRegion, outputRegion, stackRegion, regs.1, regs.2.1, regs.2.2.1,
    Crypto.Baseline.Region.Valid, Crypto.Baseline.Region.Contains, add, sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · intro p hit; omega
  · intro p hit; omega
  · intro p hit; omega

theorem finite_parser_working_grants {base : Addr} {s : CPU} {events : List (List Crypto.RISCV64.Access)}
    (access : FiniteCopyAccess s) (room : 240 ≤ (s.reg 2#5).toNat)
    (upper : (s.reg 2#5).toNat + 192 ≤ 2^64)
    (run : Replay base s events (finiteParserEntered base s))
    (readable : ∀ p, (finiteParserWorking s).Contains p → s.mem.canRead p 1 = true)
    (writable : ∀ p, (finiteParserWorking s).Contains p → s.mem.canWrite p 1 = true) :
    (∀ p, (inputRegion (finiteParserEntered base s)).Contains p → (finiteParserEntered base s).mem.canRead p 1 = true) ∧
    (∀ p, (stackRegion (finiteParserEntered base s)).Contains p → (finiteParserEntered base s).mem.canRead p 1 = true) ∧
    (∀ p, (stackRegion (finiteParserEntered base s)).Contains p → (finiteParserEntered base s).mem.canWrite p 1 = true) ∧
    (∀ p, (outputRegion (finiteParserEntered base s)).Contains p → (finiteParserEntered base s).mem.canWrite p 1 = true) := by
  have regions := finite_parser_working base s access room upper
  exact ⟨fun p h => run.keeps_read p 1 (readable p (regions.2.1 p h)),
    fun p h => run.keeps_read p 1 (readable p (regions.2.2.2 p h)),
    fun p h => run.keeps_write p 1 (writable p (regions.2.2.2 p h)),
    fun p h => run.keeps_write p 1 (writable p (regions.2.2.1 p h))⟩

end Crypto.BlsG1Uncompress.RISCV64
