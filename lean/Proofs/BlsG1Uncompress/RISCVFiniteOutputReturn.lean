import Proofs.BlsG1Uncompress.RISCVOutputReturn
import Proofs.BlsG1Uncompress.RISCVExtendedFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

def finiteZStored (base : Addr) (s : CPU) : CPU := runCopy (execute OneSite.finiteZ.setup s) 6

structure FiniteZAccess (base : Addr) (s : CPU) : Prop where
  oneValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid
  zValid : (copiedRegion (s.reg 2#5 + 96#64) 6).Valid
  separate : (copiedRegion (s.reg 2#5 + 96#64) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6)
  oneRead : ∀ n < 6, (Access.read (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  zWrite : ∀ n < 6, (Access.write (s.reg 2#5 + 96#64 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  output : OutputCopyAccess s



theorem finite_z_access_after {base : Addr} {s t : CPU} {events : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (access : FiniteZAccess base s) (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (stack : t.reg 2#5 = s.reg 2#5) (output : t.reg 18#5 = s.reg 18#5) :
    FiniteZAccess base t := by
  refine ⟨access.oneValid, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [stack] using access.zValid
  · simpa only [stack] using access.separate
  · intro n hn; exact run.keeps_access _ (access.oneRead n hn)
  · intro n hn; rw [stack]; exact run.keeps_access _ (access.zWrite n hn)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [stack] using access.output.sourceValid
    · simpa only [output] using access.output.destValid
    · simpa only [stack, output] using access.output.separate
    · intro n hn; rw [stack]; exact run.keeps_access _ (access.output.readWords n hn)
    · intro n hn; rw [output]; exact run.keeps_access _ (access.output.writeWords n hn)
    · intro slot hit; rw [stack]; exact run.keeps_access _ (access.output.frame slot hit)

theorem finite_z_values (base : Addr) (s : CPU) (pc : s.pc = base + 0x16e#64)
    (upper : (s.reg 2#5).toNat + 144 ≤ 2^64)
    (access : FiniteZAccess base s) :
    Crypto.BlsFpNeg.ARM64.readWords (finiteZStored base s).mem (s.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 2#5) ∧
    Crypto.BlsFpNeg.ARM64.readWords (finiteZStored base s).mem (s.reg 2#5 + 48#64) = Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 2#5 + 48#64) ∧
    Crypto.BlsFpNeg.ARM64.readWords (finiteZStored base s).mem (s.reg 2#5 + 96#64) = Crypto.BlsFpNeg.ARM64.readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta) := by
  have mem := (store_one OneSite.finiteZ base s pc access.oneValid access.zValid access.separate).1
  change (finiteZStored base s).mem = Crypto.BlsFp12Conjugate.copyWords s.mem (s.reg 2#5 + 96#64) (base + BitVec.ofNat 64 riscvOneDelta) 6 at mem
  have add48 : (s.reg 2#5 + 48#64).toNat = (s.reg 2#5).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add96 : (s.reg 2#5 + 96#64).toNat = (s.reg 2#5).toNat + 96 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have keep (p : Addr) (valid : (Crypto.Baseline.Region.mk p 48).Valid)
      (away : ∀ q, (Crypto.Baseline.Region.mk p 48).Contains q → ¬(copiedRegion (s.reg 2#5 + 96#64) 6).Contains q) :
      Crypto.BlsFpNeg.ARM64.readWords (finiteZStored base s).mem p = Crypto.BlsFpNeg.ARM64.readWords s.mem p := by
    rw [mem]
    apply Crypto.BlsFp12Conjugate.words_agree _ _ valid
    intro q hit
    exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ access.zValid q (away q hit)
  have xValid : (Crypto.Baseline.Region.mk (s.reg 2#5) 48).Valid := by
    simp only [Crypto.Baseline.Region.Valid]; omega
  have yValid : (Crypto.Baseline.Region.mk (s.reg 2#5 + 48#64) 48).Valid := by
    simp only [Crypto.Baseline.Region.Valid, add48]; omega
  have xAway : ∀ q, (Crypto.Baseline.Region.mk (s.reg 2#5) 48).Contains q → ¬(copiedRegion (s.reg 2#5 + 96#64) 6).Contains q := by
    simp only [Crypto.Baseline.Region.Contains, copiedRegion, add96]; intros; omega
  have yAway : ∀ q, (Crypto.Baseline.Region.mk (s.reg 2#5 + 48#64) 48).Contains q → ¬(copiedRegion (s.reg 2#5 + 96#64) 6).Contains q := by
    simp only [Crypto.Baseline.Region.Contains, copiedRegion, add48, add96]; intros; omega
  refine ⟨keep _ xValid xAway, keep _ yValid yAway, ?_⟩
  rw [mem]
  exact Crypto.BlsG1Uncompress.ARM64.copied_field _ _ _

theorem finite_output_return_paired {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (pcS : s.pc = base + 0x16e#64) (pcT : t.pc = base + 0x16e#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (stack : s.reg 2#5 = t.reg 2#5) (output : s.reg 18#5 = t.reg 18#5)
    (accessS : FiniteZAccess base s) (accessT : FiniteZAccess base t) :
    ∃ events,
      events.length ≤ 400 ∧ ExtendedReplay base polyChildren scalarChildren s events (returned true (outputCopied (finiteZStored base s))) ∧
      ExtendedReplay base polyChildren scalarChildren t events (returned true (outputCopied (finiteZStored base t))) ∧
      (∀ coordinate : Fin 3,
        (Crypto.BlsFpNeg.ARM64.readWords (returned true (outputCopied (finiteZStored base s))).mem
          (s.reg 18#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
        (Crypto.BlsFpNeg.ARM64.readWords (finiteZStored base s).mem
          (s.reg 2#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes) ∧
      (∀ coordinate : Fin 3,
        (Crypto.BlsFpNeg.ARM64.readWords (returned true (outputCopied (finiteZStored base t))).mem
          (t.reg 18#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
        (Crypto.BlsFpNeg.ARM64.readWords (finiteZStored base t).mem
          (t.reg 2#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes) ∧
      (returned true (outputCopied (finiteZStored base s))).reg 10#5 = 0#64 ∧
      (returned true (outputCopied (finiteZStored base t))).reg 10#5 = 0#64 ∧
      (returned true (outputCopied (finiteZStored base s))).reg 2#5 = s.reg 2#5 + 320#64 ∧
      (returned true (outputCopied (finiteZStored base t))).reg 2#5 = t.reg 2#5 + 320#64 ∧
      RestoredSlots (s.reg 2#5) (returned true (outputCopied (finiteZStored base s))) ∧
      RestoredSlots (t.reg 2#5) (returned true (outputCopied (finiteZStored base t))) := by
  obtain ⟨a, aLen, frontS, frontT⟩ := one_store_paired_with_words OneSite.finiteZ s t pcS pcT imageS imageT entryS entryT same
    accessS.oneValid accessS.zValid accessT.zValid accessS.separate accessT.separate accessS.oneRead accessT.oneRead accessS.zWrite accessT.zWrite
  have exitS := one_store_exit OneSite.finiteZ base s pcS accessS.oneValid accessS.zValid accessS.separate
  have exitT := one_store_exit OneSite.finiteZ base t pcT accessT.oneValid accessT.zValid accessT.separate
  have spS : (finiteZStored base s).reg 2#5 = s.reg 2#5 := exitS.2.1
  have spT : (finiteZStored base t).reg 2#5 = t.reg 2#5 := exitT.2.1
  have outS : (finiteZStored base s).reg 18#5 = s.reg 18#5 := exitS.2.2
  have outT : (finiteZStored base t).reg 18#5 = t.reg 18#5 := exitT.2.2
  have posS : (finiteZStored base s).pc = base + 0x192#64 := exitS.1
  have posT : (finiteZStored base t).pc = base + 0x192#64 := exitT.1
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have preservedS : OutputCopyAccess (finiteZStored base s) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [spS] using accessS.output.sourceValid
    · simpa only [outS] using accessS.output.destValid
    · simpa only [spS, outS] using accessS.output.separate
    · intro n hn; rw [spS]; exact frontS.keeps_access _ (accessS.output.readWords n hn)
    · intro n hn; rw [outS]; exact frontS.keeps_access _ (accessS.output.writeWords n hn)
    · intro slot hit; rw [spS]; exact frontS.keeps_access _ (accessS.output.frame slot hit)
  have preservedT : OutputCopyAccess (finiteZStored base t) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [spT] using accessT.output.sourceValid
    · simpa only [outT] using accessT.output.destValid
    · simpa only [spT, outT] using accessT.output.separate
    · intro n hn; rw [spT]; exact frontT.keeps_access _ (accessT.output.readWords n hn)
    · intro n hn; rw [outT]; exact frontT.keeps_access _ (accessT.output.writeWords n hn)
    · intro slot hit; rw [spT]; exact frontT.keeps_access _ (accessT.output.frame slot hit)
  have flow : PublicFlow [0#5, 2#5, 18#5] (finiteZStored base s) (finiteZStored base t) := by
    refine ⟨posS.trans posT.symm, ?_⟩
    intro r hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact spS.trans (stack.trans spT.symm)
    · exact outS.trans (output.trans outT.symm)
  obtain ⟨b, bLen, backS, backT, coordS, coordT, statusS, statusT, endS, endT, slotsS, slotsT⟩ :=
    output_return_paired posS posT is it es et flow (spS.trans (stack.trans spT.symm)) preservedS preservedT
  have pathS : ExtendedReplay base polyChildren scalarChildren s a (finiteZStored base s) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly frontS.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have pathT : ExtendedReplay base polyChildren scalarChildren t a (finiteZStored base t) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly frontT.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  simp only [outS, spS] at coordS endS slotsS
  simp only [outT, spT] at coordT endT slotsT
  exact ⟨_, (by simp only [List.length_append]; omega), pathS.append backS, pathT.append backT, coordS, coordT, statusS, statusT, endS, endT, slotsS, slotsT⟩

end Crypto.BlsG1Uncompress.RISCV64
