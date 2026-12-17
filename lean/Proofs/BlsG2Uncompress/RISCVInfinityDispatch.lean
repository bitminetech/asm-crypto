import Proofs.BlsG2Uncompress.RISCVEntryReplay

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def afterCompressed (s : CPU) : CPU := execute HeaderTest.compressed.code s
def afterInfinity (s : CPU) : CPU := execute HeaderTest.infinity.code (afterCompressed s)
def afterInfinityHeader (s : CPU) : CPU := execute HeaderTest.infinityHeader.code (afterInfinity s)

theorem infinity_dispatch_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (header : s.reg 19#5 = t.reg 19#5) (wire : s.reg 19#5 = 192#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 300 ∧ Replay base s events (afterInfinityHeader s) ∧
      Replay base t events (afterInfinityHeader t) ∧
      (afterInfinityHeader s).pc = base + 0x3c#64 ∧
      (afterInfinityHeader t).pc = base + 0x3c#64 := by
  have wireT : t.reg 19#5 = 192#64 := header.symm.trans wire
  have takeC (u : CPU) (h : u.reg 19#5 = 192#64) : ¬ HeaderTest.compressed.taken (u.reg 19#5) := by
    simp [HeaderTest.taken, h]
  have takeI (u : CPU) (h : u.reg 19#5 = 192#64) : ¬ HeaderTest.infinity.taken (u.reg 19#5) := by
    simp [HeaderTest.taken, h]
  obtain ⟨a, aLen, runA, runB, _⟩ := header_paired .compressed s t pcS pcT header imageS imageT entryS entryT
  obtain ⟨is, es⟩ := runA.keeps_code imageS entryS
  obtain ⟨it, et⟩ := runB.keeps_code imageT entryT
  have h1s : (afterCompressed s).reg 19#5 = 192#64 := (route_header .compressed s).header.trans wire
  have h1t : (afterCompressed t).reg 19#5 = 192#64 := (route_header .compressed t).header.trans wireT
  have p1s : (afterCompressed s).pc = base + 0x2c#64 := by
    change (execute HeaderTest.compressed.code s).pc = _
    rw [(route_header .compressed s).pc, if_neg (takeC s wire), pcS, BitVec.add_assoc]; rfl
  have p1t : (afterCompressed t).pc = base + 0x2c#64 := by
    change (execute HeaderTest.compressed.code t).pc = _
    rw [(route_header .compressed t).pc, if_neg (takeC t wireT), pcT, BitVec.add_assoc]; rfl
  obtain ⟨b, bLen, bs, bt, _⟩ := header_paired .infinity _ _ p1s p1t (h1s.trans h1t.symm) is it es et
  obtain ⟨js, fs⟩ := bs.keeps_code is es
  obtain ⟨jt, ft⟩ := bt.keeps_code it et
  have h2s : (afterInfinity s).reg 19#5 = 192#64 := (route_header .infinity (afterCompressed s)).header.trans h1s
  have h2t : (afterInfinity t).reg 19#5 = 192#64 := (route_header .infinity (afterCompressed t)).header.trans h1t
  have p2s : (afterInfinity s).pc = base + 0x34#64 := by
    change (execute HeaderTest.infinity.code (afterCompressed s)).pc = _
    rw [(route_header .infinity (afterCompressed s)).pc, if_neg (takeI _ h1s), p1s, BitVec.add_assoc]; rfl
  have p2t : (afterInfinity t).pc = base + 0x34#64 := by
    change (execute HeaderTest.infinity.code (afterCompressed t)).pc = _
    rw [(route_header .infinity (afterCompressed t)).pc, if_neg (takeI _ h1t), p1t, BitVec.add_assoc]; rfl
  obtain ⟨c, cLen, cs, ct, _⟩ := header_paired .infinityHeader _ _ p2s p2t (h2s.trans h2t.symm) js jt fs ft
  have p3s : (afterInfinityHeader s).pc = base + 0x3c#64 := by
    change (execute HeaderTest.infinityHeader.code (afterInfinity s)).pc = _
    rw [(route_header .infinityHeader (afterInfinity s)).pc]
    simp [HeaderTest.taken, h2s, p2s, BitVec.add_assoc]
  have p3t : (afterInfinityHeader t).pc = base + 0x3c#64 := by
    change (execute HeaderTest.infinityHeader.code (afterInfinity t)).pc = _
    rw [(route_header .infinityHeader (afterInfinity t)).pc]
    simp [HeaderTest.taken, h2t, p2t, BitVec.add_assoc]
  exact ⟨(a ++ b) ++ c, (by simp only [List.length_append]; omega), (runA.append bs).append cs, (runB.append bt).append ct, p3s, p3t⟩


def infinityScanned (s : CPU) : CPU := execute tailScan (afterInfinityHeader s)

theorem infinity_dispatch_scan_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (header : s.reg 19#5 = t.reg 19#5) (wire : s.reg 19#5 = 192#64)
    (input : s.reg 9#5 = t.reg 9#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : Crypto.AES128CTR.RISCV64.DataGrants tailScan (afterInfinityHeader s))
    (dataT : Crypto.AES128CTR.RISCV64.DataGrants tailScan (afterInfinityHeader t)) :
    ∃ events, events.length ≤ 400 ∧ Replay base s events (infinityScanned s) ∧ Replay base t events (infinityScanned t) := by
  obtain ⟨a, aLen, runS, runT, posS, posT⟩ := infinity_dispatch_paired s t pcS pcT header wire imageS imageT entryS entryT
  obtain ⟨is, es⟩ := runS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_code imageT entryT
  have keeps (u : CPU) : (afterInfinityHeader u).reg 9#5 = u.reg 9#5 := by
    exact (route_header .infinityHeader (afterInfinity u)).input.trans
      ((route_header .infinity (afterCompressed u)).input.trans (route_header .compressed u).input)
  have same : (afterInfinityHeader s).reg 9#5 = (afterInfinityHeader t).reg 9#5 := by rw [keeps s, keeps t, input]
  obtain ⟨b, bLen, scanS, scanT⟩ := scan_paired _ _ posS posT same is it es et dataS dataT
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), runS.append scanS, runT.append scanT⟩

#print axioms infinity_dispatch_paired
#print axioms infinity_dispatch_scan_paired

end Crypto.BlsG2Uncompress.RISCV64
