import Proofs.KzgFrInverse.X86ControlPublic

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline

private theorem scan_states {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s)
    (pc : s.rip = powerBase base + 0x83#64) (count : s.regs.get .r12 = 255#64) :
    (afterScanFirst s).ms = none ∧ (afterScanFirst s).rip = powerBase base + 0x99#64 ∧
      (afterScanLatch s).ms = none ∧ (afterScanLatch s).rip = s.rip ∧
      (afterScanLatch s).regs.get .rbp = s.regs.get .rbp ∧ (afterScanLatch s).regs.get .r12 = 254#64 := by
  let i : Fin 256 := ⟨255, by decide⟩
  let first := afterScanFirst s
  let back := afterScanLatch s
  have target : canonical (s.rip + (22#64 + TestKind.scan.displacement)) = true := by
    rw [pc, BitVec.add_assoc]
    exact r.branch_target 0xa1 (by decide +kernel)
  obtain ⟨fp, live, _, idx, ptr⟩ := read_exponent_effect .scan s i r.live count r.exponent target
  have firstPC : first.rip = powerBase base + 0x99#64 := by
    change first.rip = _ at fp
    rw [fp]
    have bit : Crypto.Kzg.FrPow.inverseWords.value.testBit i.val = false := leading_scan_bit
    rw [bit, pc, BitVec.add_assoc]
    rfl
  have legal : canonical (first.rip + (6#64 + TestKind.scan.latchDisplacement)) = true := by
    rw [firstPC, BitVec.add_assoc]
    exact r.branch_target 0x83 (by decide +kernel)
  obtain ⟨bp, bn, _, bl⟩ := latch_effect first i TestKind.scan.latchDisplacement live (idx.trans count) legal
  refine ⟨live, firstPC, bl, ?_, (latch_keeps .scan first .rbp (by decide) live legal).trans ptr, ?_⟩
  · change back.rip = _ at bp
    rw [bp, if_pos (by decide : 0 < i.val), firstPC, BitVec.add_assoc, pc]
    rfl
  · change back.regs.get .r12 = _ at bn
    rw [bn, show first.regs.get .r12 = _ from idx, count]
    rfl

theorem scan_public {base : Val} {a b : Authority} {s t : Cpu}
    (left : RoundResources base a s) (right : RoundResources base b t)
    (ps : s.rip = powerBase base + 0x83#64) (pt : t.rip = powerBase base + 0x83#64)
    (ptr : s.regs.get .rbp = t.regs.get .rbp)
    (ns : s.regs.get .r12 = 255#64) (nt : t.regs.get .r12 = 255#64) : scanEvents s = scanEvents t := by
  obtain ⟨fs, fp, ls, lp, rsp, rs⟩ := scan_states left ps ns
  obtain ⟨ft, fq, lt, lq, rtp, rt⟩ := scan_states right pt nt
  have p := ps.trans pt.symm
  unfold scanEvents
  rw [TestKind.scan.public ⟨255, by decide⟩ left.live right.live p ptr ns nt,
    TestKind.scan.latch_public fs ft (fp.trans fq.symm),
    TestKind.scan.public ⟨254, by decide⟩ ls lt (lp.trans (p.trans lq.symm)) (rsp.trans (ptr.trans rtp.symm)) rs rt]

end Crypto.Kzg.FrInverse.X86_64
