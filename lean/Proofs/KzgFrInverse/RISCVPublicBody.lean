import Proofs.KzgFrInverse.RISCVPublicPrefix
import Proofs.KzgFrInverse.RISCVPublicLoop

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open EthLib.Cryptography.Bls (Fr)

private theorem initial_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    RoundPublic (readyScan a.cpu) (readyScan b.cpu) := by
  obtain ⟨_, _, spA, dstA, expA⟩ := a.scan_registers
  obtain ⟨_, _, spB, dstB, expB⟩ := b.scan_registers
  obtain ⟨toA, _, ptrA⟩ := power_frame_register a.pc
  obtain ⟨toB, _, ptrB⟩ := power_frame_register b.pc
  refine ⟨?_, ?_, ?_⟩
  · have first := spA.trans (power_frame_sp a.pc)
    have other := spB.trans (power_frame_sp b.pc)
    exact first.trans ((congrArg (· - 288#64) same.stack).trans other.symm)
  · exact (dstA.trans toA).trans (same.destination.trans (dstB.trans toB).symm)
  · exact (expA.trans ptrA).trans (expB.trans ptrB).symm

private theorem scan_latch_state (s : CPU) (r : RoundResources base s) (count : s.reg 19#5 = 255#64) :
    (afterFirstScan s).pc = s.pc + 24#64 ∧ (afterScanBack s).pc = s.pc ∧
      (afterScanBack s).reg 19#5 = 254#64 ∧ (afterScanBack s).reg 18#5 = s.reg 18#5 := by
  have first := read_exponent_effect .scan s ⟨255, by decide⟩ count r.exponent
  have index : (afterFirstScan s).reg 19#5 = 255#64 := first.2.1.trans count
  have pc : (afterFirstScan s).pc = s.pc + 24#64 := by
    have finish : (afterFirstScan s).pc = TestSite.scan.next (s.pc + 12#64) (inverseExponent.testBit 255) := first.1
    rw [finish, leading_scan_bit]
    simp only [TestSite.next, Bool.false_eq_true, if_false, BitVec.add_assoc]
    rfl
  have latch := latch_effect (afterFirstScan s) ⟨255, by decide⟩ TestSite.scan.displacement index
  have back : (afterScanBack s).pc = s.pc := by
    have address : (afterScanBack s).pc =
        (if 0 < (255 : Nat) then (afterFirstScan s).pc + (2#64 + TestSite.scan.displacement)
          else (afterFirstScan s).pc + 6#64) := latch.1
    rw [address, if_pos (by decide : 0 < (255 : Nat)), pc, BitVec.add_assoc]
    simp [TestSite.displacement]
  have countBack : (afterScanBack s).reg 19#5 = 254#64 := latch.2.1.trans (congrArg (· - 1#64) index)
  have expBack : (afterScanBack s).reg 18#5 = s.reg 18#5 :=
    (scan_latch_pointer (afterFirstScan s)).trans (read_exponent_pointer .scan s)
  exact ⟨pc, back, countBack, expBack⟩

theorem scan_events_public {base : Addr} {s t : CPU} (rS : RoundResources base s) (rT : RoundResources base t)
    (pc : s.pc = t.pc) (shared : RoundPublic s t)
    (cntS : s.reg 19#5 = 255#64) (cntT : t.reg 19#5 = 255#64) :
    scanEvents s = scanEvents t := by
  obtain ⟨latchS, backS, countS, expS⟩ := scan_latch_state s rS cntS
  obtain ⟨latchT, backT, countT, expT⟩ := scan_latch_state t rT cntT
  have first := TestSite.scan.observations_public pc shared.exponent ⟨255, by decide⟩ cntS cntT
  have latch : observations TestSite.scan.latch (afterFirstScan s) = observations TestSite.scan.latch (afterFirstScan t) := by
    rw [TestSite.latch_observations, TestSite.latch_observations, latchS, latchT, pc]
  have later := TestSite.scan.observations_public (backS.trans (pc.trans backT.symm)) (expS.trans (shared.exponent.trans expT.symm))
    ⟨254, by decide⟩ countS countT
  exact congrArg₂ List.append (congrArg₂ List.append first latch) later

private theorem scan_inputs {base : Addr} (c : Invocation base) :
    (readLimbs (roundStart c.cpu).mem (accumulator (roundStart c.cpu))).value = encodeValue (Fr.powNat (originalFr c.cpu) 0) ∧
    (readLimbs (roundStart c.cpu).mem (copyAddress (roundStart c.cpu))).value = encodeValue (originalFr c.cpu) := by
  have memory : (roundStart c.cpu).mem = (readyScan c.cpu).mem :=
    (scan_effect (readyScan c.cpu) c.scan_registers.2.1 c.initial_resources.exponent).2.2
  have stack : (roundStart c.cpu).reg 2#5 = (readyScan c.cpu).reg 2#5 :=
    scan_keeps _ _ (by decide) (by decide)
  rw [memory, show accumulator (roundStart c.cpu) = accumulator (readyScan c.cpu) from stack,
    show copyAddress (roundStart c.cpu) = copyAddress (readyScan c.cpu) from congrArg (· + 32#64) stack]
  exact ⟨c.setup_values.1.trans (congrArg encodeValue (Fr.powNat_zero _).symm), c.setup_values.2⟩

private theorem round_start_public {base : Addr} {a b : Invocation base} (publicCall : PublicCall a b) :
    RoundPublic (roundStart a.cpu) (roundStart b.cpu) := by
  have first := initial_public publicCall
  have throughout (s : CPU) (r : Crypto.RISCV64.Reg) (a : r ≠ 19#5) (b : r ≠ 5#5) :
      (roundStart s).reg r = (readyScan s).reg r := scan_keeps _ _ a b
  exact ⟨(throughout _ _ (by decide) (by decide)).trans (first.stack.trans (throughout _ _ (by decide) (by decide)).symm),
    (throughout _ _ (by decide) (by decide)).trans (first.destination.trans (throughout _ _ (by decide) (by decide)).symm),
    (throughout _ _ (by decide) (by decide)).trans (first.exponent.trans (throughout _ _ (by decide) (by decide)).symm)⟩

set_option maxRecDepth 8192 in
theorem body_events_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    bodyEvents a.cpu = bodyEvents b.cpu := by
  have left := a.scan_registers
  have right := b.scan_registers
  have pubScan := scan_events_public a.initial_resources b.initial_resources (left.1.trans right.1.symm)
    (initial_public same) left.2.1 right.2.1
  obtain ⟨_, grantsA, locA, indexA⟩ := scan_path a.initial_resources left.1 left.2.1
  obtain ⟨_, grantsB, locB, indexB⟩ := scan_path b.initial_resources right.1 right.2.1
  have x := scan_inputs a
  have y := scan_inputs b
  have pubLoop := loop_events_public 254 (by decide) grantsA grantsB locA locB (round_start_public same) indexA indexB
    (originalFr a.cpu) (originalFr b.cpu) 0 x.2 y.2 x.1 y.1
  exact congrArg₂ List.append pubScan pubLoop

end Crypto.Kzg.FrInverse.RISCV64
