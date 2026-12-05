import Proofs.KzgFrInverse.X86ControlFrame

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def scanEvents (s : Cpu) : List Event :=
  (publicEvents TestKind.scan.code s ++ publicEvents TestKind.scan.latch (afterScanFirst s)) ++
    publicEvents TestKind.scan.code (afterScanLatch s)

theorem scan_path {base : Val} {auth : Authority} {s : Cpu}
    (r : RoundResources base auth s) (pc : s.rip = powerBase base + 0x83#64)
    (count : s.regs.get .r12 = 255#64) :
    LinkedReplay base auth s (scanEvents s) (afterScan s) ∧
      RoundResources base auth (afterScan s) ∧
      (afterScan s).rip = powerBase base + 0xa1#64 ∧
      (afterScan s).regs.get .r12 = 254#64 ∧
      (afterScan s).mem = s.mem ∧
      ∀ reg : GPR, GPR.rax ≠ reg → GPR.rcx ≠ reg → GPR.r12 ≠ reg →
        (afterScan s).regs.get reg = s.regs.get reg := by
  let first := afterScanFirst s
  let back := afterScanLatch s
  let i : Fin 256 := ⟨255, by decide⟩
  let j : Fin 256 := ⟨254, by decide⟩
  have legal : canonical (s.rip + 30#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact r.branch_target 0xa1 (by decide +kernel)
  have scanCanonical : canonical s.rip = true := pc ▸ r.branch_target 0x83 (by decide +kernel)
  have a : canonical (s.rip + (22#64 + TestKind.scan.displacement)) = true := legal
  obtain ⟨fps, flive, fmem, fn, _⟩ := read_exponent_effect .scan s i r.live count r.exponent a
  have fp : first.rip = powerBase base + 0x99#64 := by
    change first.rip = s.rip + (if TestKind.scan.taken (inverseExponent.testBit 255) then
      22#64 + TestKind.scan.displacement else 22#64) at fps
    rw [fps, leading_scan_bit, pc, BitVec.add_assoc]
    rfl
  have b : canonical (first.rip + (6#64 + TestKind.scan.latchDisplacement)) = true := by
    rw [fp, BitVec.add_assoc]
    exact r.branch_target 0x83 (by decide +kernel)
  obtain ⟨bp, bn, bm, bl⟩ := latch_effect first i TestKind.scan.latchDisplacement flive (fn.trans count) b
  have backPC : back.rip = powerBase base + 0x83#64 := by
    change back.rip = _ at bp
    rw [bp, if_pos (by decide : 0 < i.val), fp, BitVec.add_assoc]
    rfl
  have backCount : back.regs.get .r12 = 254#64 := by
    change back.regs.get .r12 = _ at bn
    rw [bn, show first.regs.get .r12 = _ from fn, count]
    rfl
  have firstKeeps (reg : GPR) (ra : GPR.rax ≠ reg) (rc : GPR.rcx ≠ reg) :
      first.regs.get reg = s.regs.get reg := read_exponent_keeps .scan s reg rc ra r.live i count a
  have backKeeps (reg : GPR) (ra : GPR.rax ≠ reg) (rc : GPR.rcx ≠ reg) (rt : GPR.r12 ≠ reg) :
      back.regs.get reg = s.regs.get reg := (latch_keeps .scan first reg rt flive b).trans (firstKeeps reg ra rc)
  have fr := r.after_control flive fmem (firstKeeps .rsp (by decide) (by decide))
    (firstKeeps .rbp (by decide) (by decide))
  have br := r.after_control bl (bm.trans fmem) (backKeeps .rsp (by decide) (by decide) (by decide))
    (backKeeps .rbp (by decide) (by decide) (by decide))
  have c : canonical (back.rip + (22#64 + TestKind.scan.displacement)) = true := by
    rw [backPC, ← pc]
    exact a
  have endKeeps (reg : GPR) (ra : GPR.rax ≠ reg) (rc : GPR.rcx ≠ reg) (rt : GPR.r12 ≠ reg) :
      (afterScan s).regs.get reg = s.regs.get reg :=
    (read_exponent_keeps .scan back reg rc ra bl j backCount c).trans (backKeeps reg ra rc rt)
  obtain ⟨ip, index, mem, live⟩ := scan_effect s r.live count r.exponent scanCanonical legal
  have finalPC : (afterScan s).rip = powerBase base + 0xa1#64 := by rw [ip, pc, BitVec.add_assoc]; rfl
  have p := TestKind.scan.replay pc r.code r.powerExec i r.live count (r.exp_grant i) r.exponent a
  have q := TestKind.scan.latch_replay fp fr.code fr.powerExec bl
  have t := TestKind.scan.replay backPC br.code br.powerExec j bl backCount (br.exp_grant j) br.exponent c
  exact ⟨(p.append q).append t,
    r.after_control live mem (endKeeps .rsp (by decide) (by decide) (by decide))
      (endKeeps .rbp (by decide) (by decide) (by decide)), finalPC, index, mem, endKeeps⟩

end Crypto.Kzg.FrInverse.X86_64
