import Proofs.BlsAggregateKeys.X86AddEntry

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1AddAffine (source)
open Crypto.BlsG1AddAffine.X86_64 (linkRegion stackRegion)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 20000
set_option maxHeartbeats 4600000

variable {adx : Bool} {base : Val} {s : Session adx base} {t : Cpu}
  {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Adding.stack_eq (h : Adding s i k p q t) :
    stackRegion t = (layoutAt s.cpu).part 1216 1288 := by
  unfold stackRegion Stack.part Crypto.HMACSHA256.regionSlice Stack.area Crypto.HMACSHA256.stackRegion
  rw [h.stack]
  simp only [layoutAt,Stack.bytes]
  congr 1
  bv_omega

theorem Adding.link_eq (h : Adding s i k p q t) :
    linkRegion t = (layoutAt s.cpu).part 2504 8 := by
  unfold linkRegion Stack.part Crypto.HMACSHA256.regionSlice Stack.area Crypto.HMACSHA256.stackRegion
  rw [h.stack]
  simp only [layoutAt,Stack.bytes]
  congr 1
  bv_omega

theorem Adding.areas_at (h : Adding s i k p q t) :
    AddRegions (layoutAt s.cpu) 288 (stackRegion t) (BlsG1AddAffine.X86_64.layout t) := by
  have g := s.res.placed.good
  rw [h.stack_eq]
  exact {h.areas with
    stack := g.extent _ _ (by change 1216+1288 ≤ 3000;decide)
    subset := g.subset 1216 1288 0 2512 (by decide) (by decide) (by change 0+2512 ≤ 3000;decide)}

theorem Adding.links (h : Adding s i k p q t) :
    (linkRegion t).Valid ∧ (stackRegion t).Disjoint (linkRegion t) ∧
    (pointRegion (BlsG1AddAffine.X86_64.layout t).destination).Disjoint (linkRegion t) ∧
    ∀ x, (linkRegion t).Contains x → (workStack s.cpu).Contains x := by
  have g := s.res.placed.good
  rw [h.stack_eq,h.link_eq,h.areas.output]
  have z : 2504+8 ≤ (layoutAt s.cpu).bytes := by change 2504+8 ≤ 3000;decide
  exact ⟨g.extent _ _ z,g.separate _ _ _ _ (by decide) z,
    fun x hit => g.separate 2504 8 (2512+288) 144 (by decide)
      (by change 2512+288+144 ≤ 3000;decide) x ⟨hit.2,hit.1⟩,g.inside _ _ z⟩

theorem Adding.aligned (h : Adding s i k p q t) :
    (∀ side, (source (BlsG1AddAffine.X86_64.layout t) side).toNat % 8 = 0) ∧
    (BlsG1AddAffine.X86_64.layout t).destination.toNat % 8 = 0 ∧
    (t.regs.get .rsp).toNat % 16 = 8 := by
  have room := s.res.room
  have align := s.res.stackAlign
  have low : (layoutAt s.cpu).low.toNat % 8 = 0 := by
    change (s.cpu.regs.get .rsp - 488#64).toNat % 8 = 0
    rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Nat.le_trans (by decide : 488 ≤ 3000) room)]
    change ((s.cpu.regs.get .rsp).toNat - 488) % 8 = 0
    omega
  refine ⟨?_,?_,?_⟩
  · intro side
    cases side
    · change (BlsG1AddAffine.X86_64.layout t).first.toNat % 8 = 0
      rw [h.areas.first];exact low
    · change (BlsG1AddAffine.X86_64.layout t).second.toNat % 8 = 0
      rw [h.areas.second,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,low];decide
  · rw [h.areas.destination,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,low];decide
  · rw [h.stack,BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using Nat.le_trans (by decide : 496 ≤ 3000) room)]
    change ((s.cpu.regs.get .rsp).toNat - 496) % 16 = 8
    omega

theorem one_eq (base : Val) : BlsG1AddAffine.X86_64.oneRegion (addBase base) = oneLiteral base := by
  change (⟨base + BitVec.ofInt 64 (-28016) + 65368#64,48⟩ : Region) = _
  rw [BitVec.add_assoc]
  rfl

end Crypto.BlsAggregateKeys.X86_64
