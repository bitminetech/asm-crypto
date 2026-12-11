import Proofs.BlsG1InSubgroup.RISCVComparePhase
import Proofs.BlsG1InSubgroup.RISCVProbeAmbient

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations runDecoded DataGrants public_path publicPath)
open Crypto.BlsG1Double.RISCV64 (ReadWindow testCycle)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

attribute [local irreducible] runDecoded observations Probe.scanned riscvInstructions

def productMarked (s : CPU) := runDecoded productMarker (Probe.productZ.scanned s)

private abbrev productProbeEvents (s : CPU) :=
  observations (Probe.productZ.args.map .core) s ++ loopObservations testCycle (execute Probe.productZ.args s) 6

theorem retire_product_probe {base : Addr} {initial s actual : CPU}
    {env : MemorySchedule (scopeAt base initial).protected} {tick : Nat} {machine : Machine} {z : Fp}
    (pc : s.pc = base + 92#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (valid : (wrapperRegion base).Valid)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (stackValid : (fullStack initial).Valid)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (read : ReadWindow (fullStack initial) s.mem)
    (value : FieldValue s (s.reg 2#5 + 96#64) z)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let scanned := Probe.productZ.scanned s
    let events := productProbeEvents s ++ observations productMarker scanned
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base initial).protected (productMarked s) out ∧
      out.reg 20#5 = boolWord (!FieldOps.isZero z) ∧
      out.pc = base + 120#64 ∧
      (∀ a, (scopeAt base initial).protected a → out.mem.cells a = s.mem.cells a) ∧
      (∀ r ∈ wrapperRetained, r ≠ 20#5 → out.reg r = s.reg r) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  let scanned := Probe.productZ.scanned s
  have position : s.pc = base + BitVec.ofNat 64 Probe.productZ.start := pc
  have window : ReadWindow ⟨Probe.productZ.address s,48⟩ s.mem := by
    intro off aligned fits
    have addr : Probe.productZ.address s + BitVec.ofNat 64 off =
        (fullStack initial).base + BitVec.ofNat 64 (2144 + off) := by
      change s.reg 2#5 + 96#64 + BitVec.ofNat 64 off = _
      unfold fullStack
      rw [stack,BitVec.ofNat_add]
      bv_omega
    rw [show (⟨Probe.productZ.address s,48⟩ : Crypto.Baseline.Region).base + BitVec.ofNat 64 off = _ from addr]
    exact read (2144 + off) (by omega)
      (by change off + 8 ≤ 48 at fits; change 2144 + off + 8 ≤ 2496; omega)
  have location : (⟨Probe.productZ.address s,48⟩ : Region) = slice (fullStack initial) 2144 48 := by
    change (⟨s.reg 2#5 + 96#64,48⟩ : Region) = ⟨initial.reg 2#5 - 2496#64 + 2144#64,48⟩
    rw [stack]
    congr 1
    bv_omega
  have extent : (⟨Probe.productZ.address s,48⟩ : Region).Valid := by
    rw [location]
    exact slice_valid _ _ _ stackValid (by change 2144 + 48 ≤ 2496; decide) (by decide)
  have held p (h : (⟨Probe.productZ.address s,48⟩ : Region).Contains p) :
      (scopeAt base initial).protected p := by
    rw [location] at h
    exact .inr (.inl (slice_inside _ _ _ stackValid (by change 2144 + 48 ≤ 2496; decide) (by decide) p h))
  obtain ⟨middle,live,probe,current,hardware,agreement,firstRights⟩ :=
    Probe.retire_ambient (tick := tick) .productZ position align entry
      window extent held incoming placed ram board view
  have scan := Probe.productZ.scan_result s
  have scannedPC : scanned.pc = base + 116#64 := by
    calc
      scanned.pc = s.pc + 24#64 := scan.2.1
      _ = base + 116#64 := by rw [pc,BitVec.add_assoc]; rfl
  have scannedMem : scanned.mem = s.mem := scan.2.2
  have newCode := code_after_child entry (fun j _ => congrArg (·.cells (base + BitVec.ofNat 64 j)) scannedMem)
  have setup : DataGrants productMarker scanned := ⟨rfl,True.intro⟩
  obtain ⟨final,out,marked,done,stable,same,lastRights⟩ :=
    retire_fragment_ambient (tick := tick + (productProbeEvents s).length) marker_bytes.2.1 scannedPC align newCode
      (live_wrapper_code newCode valid agreement) agreement setup ⟨rfl,True.intro⟩
      (public_path (s := Crypto.BlsFp6Mul.RISCV64.view (scopeAt base initial) scanned) (t := scanned)
        (show publicPath productMarker [] = some [] by decide +kernel) ⟨rfl,fun _ _ => rfl⟩).1
      ram (board.of_system hardware) current
  have mark := product_marker scanned
  have scanValue : (readWords s.mem (Probe.productZ.address s)).value = fromFp z := value
  have test : (scanned.reg 5#5 != 0#64) = !FieldOps.isZero z := by
    have scannedWord : scanned.reg 5#5 = (readWords s.mem (Probe.productZ.address s)).orReduce := scan.1
    have logic : (scanned.reg 5#5 == 0#64) = FieldOps.isZero z := by
      exact (congrArg (· == 0#64) scannedWord).trans
        ((Crypto.BlsG1Add.zero_reduce _).trans
          ((congrArg (· == 0) scanValue).trans (Crypto.BlsG1InSubgroup.encoded_zero z)))
    exact congrArg Bool.not logic
  have reg (r : Reg) : out.reg r = (productMarked s).reg r := by
    change out.reg r = (runDecoded productMarker scanned).reg r
    unfold CPU.reg
    rw [same.registers]
  have target : out.pc = base + 120#64 := by
    rw [← same.pc,mark.2.2,scannedPC,BitVec.add_assoc]
    rfl
  refine ⟨final,out,MixedRun.aes probe ?_,done,hardware.trans stable,same,
    (reg _).trans (mark.1.trans (congrArg boolWord test)),target,?_,?_,?_⟩
  · simpa only [List.append_nil] using MixedRun.aes marked (MixedRun.nil _ _ _)
  · intro a held
    exact (same.memory a held).symm.trans (congrArg (·.cells a) (mark.2.1.trans scannedMem))
  · intro r held other
    exact (reg r).trans ((product_marker_retains scanned r held other).trans (Probe.productZ.retains s r held))
  · intro e member a use
    exact (List.mem_append.mp member).elim (fun h => firstRights e h a use) (fun h => lastRights e h a use)

#print axioms retire_product_probe

end Crypto.BlsG1InSubgroup.RISCV64
