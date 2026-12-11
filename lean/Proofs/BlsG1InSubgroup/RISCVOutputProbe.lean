import Proofs.BlsG1InSubgroup.RISCVReturn
import Proofs.BlsG1InSubgroup.RISCVFieldValues
import Proofs.BlsFp2SignBit.Arithmetic

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess Region)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.BlsG1Double.RISCV64 (ReadWindow testCycle)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

attribute [local irreducible] runDecoded observations Probe.scanned
  Crypto.BlsG1InSubgroup.Image.riscvInstructions

private abbrev sumProbeEvents (s : CPU) :=
  observations (Probe.sum.args.map .core) s ++ loopObservations testCycle (execute Probe.sum.args s) 6

theorem retire_sum_probe_and_finish {base : Addr} {initial s actual : CPU}
    {env : MemorySchedule (scopeAt base initial).protected} {tick : Nat} {machine : Machine}
    {pInf goodX : Bool} {sum : Fp}
    (pc : s.pc = base + 280#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (destination : s.reg 18#5 = initial.reg 11#5) (valid : (resultRegion initial).Valid)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true)
    (p : s.reg 19#5 = boolWord pInf) (x : s.reg 20#5 = boolWord goodX)
    (value : FieldValue s (s.reg 2#5 + 144#64) sum)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64) (stackValid : (fullStack initial).Valid)
    (stackApart : (fullStack initial).Disjoint (resultRegion initial))
    (codeValid : (wrapperRegion base).Valid) (codeApart : (wrapperRegion base).Disjoint (resultRegion initial))
    (read : ReadWindow (fullStack initial) s.mem) (saved : SavedImage initial s)
    (link : (initial.reg 1#5).toNat % 2 = 0)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let scanned := Probe.sum.scanned s
    let afterStore := runDecoded (wrapperSpan 107 5) scanned
    let events := sumProbeEvents s ++ (observations (wrapperSpan 107 5) scanned ++ observations (wrapperSpan 112 15) afterStore)
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = initial.reg 2#5 ∧ out.pc = initial.reg 1#5 ∧
      out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register) ∧
      out.mem.read64 (initial.reg 11#5) = boolWord (pInf || (goodX && FieldOps.isZero sum)) ∧
      (∀ a, (scopeAt base initial).protected a → ¬(resultRegion initial).Contains a →
        out.mem.cells a = s.mem.cells a) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  let scanned := Probe.sum.scanned s
  let probeEvents := sumProbeEvents s
  have probeReady : s.pc = base + BitVec.ofNat 64 Probe.sum.start := pc
  have window : ReadWindow ⟨Probe.sum.address s,48⟩ s.mem := by
    intro off aligned fits
    have addr : Probe.sum.address s + BitVec.ofNat 64 off =
        (fullStack initial).base + BitVec.ofNat 64 (2192 + off) := by
      change s.reg 2#5 + 144#64 + BitVec.ofNat 64 off = _
      unfold fullStack
      rw [stack,BitVec.ofNat_add]
      bv_omega
    rw [show (⟨Probe.sum.address s,48⟩ : Crypto.Baseline.Region).base + BitVec.ofNat 64 off = _ from addr]
    exact read (2192 + off) (by omega) (by change off + 8 ≤ 48 at fits; change 2192 + off + 8 ≤ 2496; omega)
  have location : (⟨Probe.sum.address s,48⟩ : Region) =
      Crypto.BlsFp12Conjugate.slice (fullStack initial) (2048 + 144) 48 :=
    work_field_slice stack 144
  have extent : (⟨Probe.sum.address s,48⟩ : Region).Valid := by
    rw [location]
    exact slice_valid _ _ _ stackValid (by change 2192 + 48 ≤ 2496; decide) (by decide)
  have held p (inside : (⟨Probe.sum.address s,48⟩ : Region).Contains p) :
      (scopeAt base initial).protected p := by
    rw [location] at inside
    exact .inr (.inl (slice_inside _ _ _ stackValid (by change 2192 + 48 ≤ 2496; decide) (by decide) p inside))
  obtain ⟨middle,live,head,current,hardware,agreed,firstRights⟩ :=
    Probe.retire_ambient (tick := tick) .sum probeReady align entry window extent held incoming placed ram board view
  have scan := Probe.sum.scan_result s
  have eqMem : scanned.mem = s.mem := scan.2.2
  have keep (r : Crypto.RISCV64.Reg) (held : r ∈ wrapperRetained) := Probe.sum.retains s r held
  have afterProbe : scanned.pc = base + 304#64 := by
    calc
      scanned.pc = s.pc + 24#64 := scan.2.1
      _ = base + 304#64 := by rw [pc,BitVec.add_assoc]; rfl
  have readWordsEq : (readWords s.mem (Probe.sum.address s)).value = fromFp sum := by
    exact value
  have scanZero : (scanned.reg 5#5 = 0#64) ↔ FieldOps.isZero sum = true := by
    have zero : (readWords s.mem (Probe.sum.address s)).orReduce = 0#64 ↔
        (readWords s.mem (Probe.sum.address s)).value = 0 := by
      simpa only [Crypto.BlsFpNeg.ofLE_words] using Crypto.BlsFp2SignBit.zero_reduce (readWords s.mem (Probe.sum.address s))
    have math : fromFp sum = 0 ↔ FieldOps.isZero sum = true := by
      rw [← Crypto.BlsG1InSubgroup.encoded_zero,beq_iff_eq]
    have scannedWord : scanned.reg 5#5 = (readWords s.mem (Probe.sum.address s)).orReduce := scan.1
    rw [scannedWord]
    exact zero.trans (readWordsEq.symm ▸ math)
  have newCode := code_after_child entry (fun j _ => congrArg (·.cells (base + BitVec.ofNat 64 j)) eqMem)
  have liveCode : ScheduledCode env riscvInstructions base live := by
    apply code_after_child newCode
    intro j hj
    apply Eq.symm
    apply agreed.memory
    exact .inl (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ codeValid j hj))))))
  have writeResult : (Access.write (scanned.reg 18#5) .double).permitted scanned.mem = true := by
    rw [eqMem,keep 18#5 (by decide)]
    exact write
  have destination' : scanned.reg 18#5 = initial.reg 11#5 := (keep 18#5 (by decide)).trans destination
  have stack' : scanned.reg 2#5 = initial.reg 2#5 - 448#64 := (keep 2#5 (by decide)).trans stack
  have grants : ReadWindow (fullStack initial) scanned.mem := eqMem.symm ▸ read
  have saved' : SavedImage initial scanned := by
    intro i
    rw [eqMem]
    exact saved i
  have p' : scanned.reg 19#5 = boolWord pInf := (keep 19#5 (by decide)).trans p
  have x' : scanned.reg 20#5 = boolWord goodX := (keep 20#5 (by decide)).trans x
  obtain ⟨final,out,tail,finished,stable,status,sp,ret,gp,tp,registers,answer,frame,lastRights⟩ :=
    retire_result_and_release (tick := tick + probeEvents.length) afterProbe align newCode liveCode agreed
      destination' valid writeResult p' x' scanZero stack' stackValid stackApart codeValid codeApart grants saved' link ram
      (board.of_system hardware) current
  exact ⟨final,out,MixedRun.aes head tail,finished,hardware.trans stable,status,sp,ret,
    gp.trans (keep 3#5 (by decide)),tp.trans (keep 4#5 (by decide)),registers,answer,
    fun a held away => (frame a held away).trans (congrArg (·.cells a) eqMem),
    fun e member a use => (List.mem_append.mp member).elim (fun h => firstRights e h a use) (fun h => lastRights e h a use)⟩

#print axioms retire_sum_probe_and_finish

end Crypto.BlsG1InSubgroup.RISCV64
