import Proofs.KzgFrInverse.RISCVRoundResources

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (observations)

def afterFirstScan (s : CPU) := run (readExponent .scan) s
def afterScanBack (s : CPU) := runLatch TestSite.scan.displacement (afterFirstScan s)

def scanEvents (s : CPU) : List (List Access) :=
  (observations (readExponent .scan) s ++ observations TestSite.scan.latch (afterFirstScan s)) ++
    observations (readExponent .scan) (afterScanBack s)

set_option maxRecDepth 8192 in
theorem scan_path {base : Addr} {s : CPU} (r : RoundResources base s)
    (pc : s.pc = powerBase base + 0x60#64) (count : s.reg 19#5 = 255#64) :
    LinkedReplay base s (scanEvents s) (afterScan s) ∧ RoundResources base (afterScan s) ∧
      (afterScan s).pc = powerBase base + 0x80#64 ∧ (afterScan s).reg 19#5 = 254#64 := by
  let left := afterFirstScan s
  let back := afterScanBack s
  have grant := r.exponent_access ⟨255, by decide⟩
  have start := TestSite.scan.replay pc r.code r.powerExec ⟨255, by decide⟩ count grant.1 grant.2
  have tested := read_exponent_effect .scan s ⟨255, by decide⟩ count r.exponent
  have cursor : left.reg 19#5 = 255#64 := tested.2.1.trans count
  have atLatch : left.pc = powerBase base + 0x78#64 := by
    have effect : left.pc = TestSite.scan.next (s.pc + 12#64) (inverseExponent.testBit 255) := tested.1
    rw [effect, pc, leading_scan_bit]
    simp only [TestSite.next, Bool.false_eq_true, if_false, BitVec.add_assoc]
    rfl
  have first := r.after_control (t := left) tested.2.2
    (TestSite.scan.control_keeps s _ (by decide)) (TestSite.scan.control_keeps s _ (by decide))
  have latch := TestSite.scan.latch_replay atLatch first.code first.powerExec
  have ret := latch_effect left ⟨255, by decide⟩ TestSite.scan.displacement cursor
  have backPC : back.pc = powerBase base + 0x60#64 := by
    have pointer : back.pc = (if 0 < (255 : Nat) then left.pc + (2#64 + TestSite.scan.displacement) else left.pc + 6#64) := ret.1
    rw [pointer, if_pos (by decide : 0 < (255 : Nat)), atLatch, BitVec.add_assoc]
    rfl
  have backCount : back.reg 19#5 = 254#64 := ret.2.1.trans (congrArg (· - 1#64) cursor)
  have keep (u : CPU) (r : Reg) (different : r ≠ 19#5) :
      (runLatch TestSite.scan.displacement u).reg r = u.reg r := by
    apply run_keeps_register TestSite.scan.latch
    have slots : TestSite.scan.latch.map Crypto.X25519.Invert.RISCV64.Op.registerTarget = [some 19#5, none] := by decide
    have legal : (TestSite.scan.latch.map Crypto.X25519.Invert.RISCV64.Op.registerTarget).all (· != some r) = true := by
      rw [slots]
      simp [Ne.symm different]
    simpa only [List.all_map, Function.comp_def] using legal
  have restored := first.after_control (t := back) ret.2.2 (keep left _ (by decide)) (keep left _ (by decide))
  have permit := restored.exponent_access ⟨254, by decide⟩
  have second := TestSite.scan.replay backPC restored.code restored.powerExec ⟨254, by decide⟩ backCount permit.1 permit.2
  have state := read_exponent_effect .scan back ⟨254, by decide⟩ backCount restored.exponent
  have done := restored.after_control (t := afterScan s) state.2.2
    (TestSite.scan.control_keeps back _ (by decide)) (TestSite.scan.control_keeps back _ (by decide))
  have squarePC : (afterScan s).pc = powerBase base + 0x80#64 := by
    have location : (afterScan s).pc = TestSite.scan.next (back.pc + 12#64) (inverseExponent.testBit 254) := state.1
    rw [location, backPC, second_scan_bit]
    simp only [TestSite.next, if_true, BitVec.add_assoc]
    rfl
  exact ⟨(start.append latch).append second, done, squarePC, state.2.1.trans backCount⟩

end Crypto.Kzg.FrInverse.RISCV64
