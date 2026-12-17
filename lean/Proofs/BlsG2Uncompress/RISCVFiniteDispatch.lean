import Proofs.BlsG2Uncompress.RISCVInfinityDispatch

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_dispatch_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (compressed : s.reg 19#5 &&& 128#64 ≠ 0#64)
    (finite : s.reg 19#5 &&& 64#64 = 0#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (afterInfinity s) ∧ Replay base t events (afterInfinity t) ∧
      (afterInfinity s).pc = base + 0x118#64 ∧ (afterInfinity t).pc = base + 0x118#64 ∧
      PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] (afterInfinity s) (afterInfinity t) := by
  have header := same.regs 19#5 (by decide)
  have notC : ¬HeaderTest.compressed.taken (s.reg 19#5) := compressed
  obtain ⟨a, aLen, frontS, frontT, _⟩ := header_paired .compressed s t pcS pcT header imageS imageT entryS entryT
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have p1s : (afterCompressed s).pc = base + 0x2c#64 := by
    change (execute HeaderTest.compressed.code s).pc = _
    rw [(route_header .compressed s).pc, if_neg notC, pcS, BitVec.add_assoc]; rfl
  have notCT : ¬HeaderTest.compressed.taken (t.reg 19#5) := by rw [← header]; exact notC
  have p1t : (afterCompressed t).pc = base + 0x2c#64 := by
    change (execute HeaderTest.compressed.code t).pc = _
    rw [(route_header .compressed t).pc, if_neg notCT, pcT, BitVec.add_assoc]; rfl
  have h1 : (afterCompressed s).reg 19#5 = (afterCompressed t).reg 19#5 :=
    (route_header .compressed s).header.trans (header.trans (route_header .compressed t).header.symm)
  obtain ⟨b, bLen, backS, backT, _⟩ := header_paired .infinity _ _ p1s p1t h1 is it es et
  have takeS : HeaderTest.infinity.taken ((afterCompressed s).reg 19#5) := by
    change (afterCompressed s).reg 19#5 &&& 64#64 = 0#64
    have h := (route_header .compressed s).header
    change (afterCompressed s).reg 19#5 = s.reg 19#5 at h
    rw [h]; exact finite
  have takeT : HeaderTest.infinity.taken ((afterCompressed t).reg 19#5) := by rw [← h1]; exact takeS
  have endS : (afterInfinity s).pc = base + 0x118#64 := by
    change (execute HeaderTest.infinity.code (afterCompressed s)).pc = _
    rw [(route_header .infinity _).pc, if_pos takeS, p1s, BitVec.add_assoc]; rfl
  have endT : (afterInfinity t).pc = base + 0x118#64 := by
    change (execute HeaderTest.infinity.code (afterCompressed t)).pc = _
    rw [(route_header .infinity _).pc, if_pos takeT, p1t, BitVec.add_assoc]; rfl
  have flow1 := (public_fragment (ops := HeaderTest.compressed.code)
    (selected := [0#5, 2#5, 9#5, 18#5, 19#5]) (by decide +kernel) same).2
  have flow2 := (public_fragment (ops := HeaderTest.infinity.code)
    (selected := [0#5, 2#5, 9#5, 18#5, 19#5]) (by decide +kernel) flow1).2
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, endS, endT, flow2⟩

#print axioms finite_dispatch_paired

end Crypto.BlsG2Uncompress.RISCV64
