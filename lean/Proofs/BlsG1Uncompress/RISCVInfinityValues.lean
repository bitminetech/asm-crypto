import Proofs.BlsG1Uncompress.RISCVInfinityScanReturn
import Proofs.BlsG1Uncompress.InfinityStoreValues
import Proofs.BlsG1Uncompress.ReferenceAgreement

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Baseline (Region)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_store_values (base : Addr) (s : CPU) (pc : s.pc = base + 0x7c#64)
    (srcValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid)
    (xValid : (copiedRegion (s.reg 18#5) 6).Valid)
    (yValid : (copiedRegion (s.reg 18#5 + 48#64) 6).Valid)
    (zValid : (copiedRegion (s.reg 18#5 + 96#64) 6).Valid)
    (xSource : (copiedRegion (s.reg 18#5) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6))
    (ySource : (copiedRegion (s.reg 18#5 + 48#64) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6))
    (sourceAwayX : ∀ p, (Region.mk (base + BitVec.ofNat 64 riscvOneDelta) 48).Contains p → ¬(copiedRegion (s.reg 18#5) 6).Contains p)
    (xAwayY : ∀ p, (Region.mk (s.reg 18#5) 48).Contains p → ¬(copiedRegion (s.reg 18#5 + 48#64) 6).Contains p)
    (xAwayZ : ∀ p, (Region.mk (s.reg 18#5) 48).Contains p → ¬(copiedRegion (s.reg 18#5 + 96#64) 6).Contains p)
    (yAwayZ : ∀ p, (Region.mk (s.reg 18#5 + 48#64) 48).Contains p → ¬(copiedRegion (s.reg 18#5 + 96#64) 6).Contains p) :
    (readWords (infinityZState s).mem (s.reg 18#5)).bytes =
        (readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes ∧
      (readWords (infinityZState s).mem (s.reg 18#5 + 48#64)).bytes =
        (readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes ∧
      (readWords (infinityZState s).mem (s.reg 18#5 + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0 := by
  let s1 := infinityXState s
  let s2 := infinityYState s
  have first := one_store_exit .infinityX base s pc srcValid xValid xSource
  have pc1 : s1.pc = base + 0x9e#64 := first.1
  have output1 : s1.reg 18#5 = s.reg 18#5 := first.2.2
  have yValid1 : (copiedRegion (OneSite.infinityY.destination s1) 6).Valid := by
    change (copiedRegion (s1.reg 18#5 + 48#64) 6).Valid
    rw [output1]; exact yValid
  have ySource1 : (copiedRegion (OneSite.infinityY.destination s1) 6).Disjoint
      (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6) := by
    change (copiedRegion (s1.reg 18#5 + 48#64) 6).Disjoint _
    rw [output1]; exact ySource
  have second := one_store_exit .infinityY base s1 pc1 srcValid yValid1 ySource1
  have output2 : s2.reg 18#5 = s.reg 18#5 := second.2.2.trans output1
  have mem1 : s1.mem = copyWords s.mem (s.reg 18#5) (base + BitVec.ofNat 64 riscvOneDelta) 6 := by
    exact (store_one .infinityX base s pc srcValid xValid xSource).1
  have mem2 : s2.mem = copyWords s1.mem (s.reg 18#5 + 48#64) (base + BitVec.ofNat 64 riscvOneDelta) 6 := by
    have h := (store_one .infinityY base s1 pc1 srcValid yValid1 ySource1).1
    change s2.mem = _ at h
    change s2.mem = copyWords s1.mem (s1.reg 18#5 + 48#64) _ _ at h
    rw [output1] at h
    exact h
  have mem3 : (infinityZState s).mem = writeWords s2.mem (s.reg 18#5 + 96#64) (fun _ => 0#64) 6 := by
    have h := zero_output s2
    change (infinityZState s).mem = _ at h
    rw [output2] at h
    exact h
  rw [mem3, mem2, mem1]
  exact Crypto.BlsG1Uncompress.infinity_stored_values s.mem (base + BitVec.ofNat 64 riscvOneDelta)
    (s.reg 18#5) (s.reg 18#5 + 48#64) (s.reg 18#5 + 96#64)
    srcValid xValid yValid zValid xValid yValid sourceAwayX xAwayY xAwayZ yAwayZ


theorem valid_infinity_reference (input : Vector UInt8 48)
    (head : input[0] = 0xc0)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1 = true) :
    Crypto.BlsG1Uncompress.reference input =
      some ⟨EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus),
        EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus), EthLib.Base.ByteOrder.toLE 48 0⟩ := by
  have compressed : input[0] &&& 0x80 ≠ 0 := by rw [head]; decide
  have infinity : input[0] &&& 0x40 ≠ 0 := by rw [head]; decide
  rw [← Crypto.BlsG1Uncompress.schedule_eq_reference input,
    Crypto.BlsG1Uncompress.schedule_infinity input compressed infinity]
  simp only [head, tail, and_self, if_true]

theorem infinity_return_memory (s : CPU) : (infinityReturned s).mem = (infinityZState s).mem ∧
    (infinityReturned s).reg 10#5 = 0#64 := by
  have effect := returned_effect true (infinityJumped s)
  refine ⟨?_, effect.1⟩
  change (returned true (infinityJumped s)).mem = _
  rw [effect.2.2]
  change (Crypto.BlsFp2Sgn0.RISCV64.execute [infinityJump] (infinityZState s)).mem = _
  rw [infinity_jump_effect]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_return_matches_reference (base : Addr) (input : Vector UInt8 48) (s : CPU)
    (pc : s.pc = base + 0x7c#64) (head : input[0] = 0xc0)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1 = true)
    (literal : (readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes =
      EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus))
    (srcValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid)
    (xValid : (copiedRegion (s.reg 18#5) 6).Valid)
    (yValid : (copiedRegion (s.reg 18#5 + 48#64) 6).Valid)
    (zValid : (copiedRegion (s.reg 18#5 + 96#64) 6).Valid)
    (xSource : (copiedRegion (s.reg 18#5) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6))
    (ySource : (copiedRegion (s.reg 18#5 + 48#64) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6))
    (sourceAwayX : ∀ p, (Region.mk (base + BitVec.ofNat 64 riscvOneDelta) 48).Contains p → ¬(copiedRegion (s.reg 18#5) 6).Contains p)
    (xAwayY : ∀ p, (Region.mk (s.reg 18#5) 48).Contains p → ¬(copiedRegion (s.reg 18#5 + 48#64) 6).Contains p)
    (xAwayZ : ∀ p, (Region.mk (s.reg 18#5) 48).Contains p → ¬(copiedRegion (s.reg 18#5 + 96#64) 6).Contains p)
    (yAwayZ : ∀ p, (Region.mk (s.reg 18#5 + 48#64) 48).Contains p → ¬(copiedRegion (s.reg 18#5 + 96#64) 6).Contains p) :
    Crypto.BlsG1Uncompress.reference input = some ⟨
      (readWords (infinityReturned s).mem (s.reg 18#5)).bytes,
      (readWords (infinityReturned s).mem (s.reg 18#5 + 48#64)).bytes,
      (readWords (infinityReturned s).mem (s.reg 18#5 + 96#64)).bytes⟩ ∧
      (infinityReturned s).reg 10#5 = 0#64 := by
  have values := infinity_store_values base s pc srcValid xValid yValid zValid xSource ySource
    sourceAwayX xAwayY xAwayZ yAwayZ
  have returned := infinity_return_memory s
  rw [returned.1, values.1, values.2.1, values.2.2, literal]
  exact ⟨valid_infinity_reference input head tail, returned.2⟩

end Crypto.BlsG1Uncompress.RISCV64
