import Proofs.BlsG2Uncompress.RISCVInfinityScanReturn

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Baseline (Region)
open EthLib.Base.ByteOrder (toLE)

theorem valid_infinity_reference (input : Input)
    (head : input[0] = 0xc0)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1 = true) :
    reference input = some infinityPoint := by
  rw [dispatch_eq input 0xc0#8 head, tail]
  rfl

theorem infinity_return_memory (s : CPU) : (infinityReturned s).mem = (infinityStored s).mem ∧
    (infinityReturned s).reg 10#5 = 0#64 := by
  have effect := returned_effect true (infinityJumped s)
  refine ⟨?_, effect.1⟩
  change (returned true (infinityJumped s)).mem = _
  rw [effect.2.2]
  change (Crypto.BlsFp2Sgn0.RISCV64.execute [infinityJump] (infinityStored s)).mem = _
  rw [infinity_jump_effect]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_return_matches_reference (base : Addr) (input : Input) (s : CPU)
    (pc : s.pc = base + 0xac#64) (p : StorePermissions base s)
    (head : input[0] = 0xc0)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1 = true)
    (literal : (readWords s.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus))
    (src : (Region.mk (base + BitVec.ofNat 64 riscvOneDelta) 48).Valid)
    (dest : (pointRegion (s.reg 18#5)).Valid)
    (sep : (Region.mk (base + BitVec.ofNat 64 riscvOneDelta) 48).Disjoint (pointRegion (s.reg 18#5))) :
    reference input = some (readPoint (infinityReturned s).mem (s.reg 18#5)) ∧
      (infinityReturned s).reg 10#5 = 0#64 := by
  refine ⟨?_, (infinity_return_memory s).2⟩
  rw [valid_infinity_reference input head tail, (infinity_return_memory s).1,
    (store_effect s pc p).memory, infinity_value _ _ _ dest src sep literal]

#print axioms valid_infinity_reference
#print axioms infinity_return_memory
#print axioms infinity_return_matches_reference

end Crypto.BlsG2Uncompress.RISCV64
