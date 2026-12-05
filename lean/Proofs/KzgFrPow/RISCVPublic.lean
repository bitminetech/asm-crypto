import Proofs.KzgFrPow.RISCVFinish
import Proofs.KzgFrInverse.RISCVPublicLoop
import Proofs.KzgFrInverse.RISCVPublicPrefix

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (observations)

structure PublicCall {base : Addr} {leftScope rightScope : CPU → Crypto.Baseline.BorrowScope}
    (a : Invocation base leftScope) (b : Invocation base rightScope) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  destination : a.cpu.reg 10#5 = b.cpu.reg 10#5
  source : a.cpu.reg 11#5 = b.cpu.reg 11#5
  exponent : a.cpu.reg 12#5 = b.cpu.reg 12#5
  bits : (exponentAt a.cpu).value = (exponentAt b.cpu).value
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

private theorem setup_prefix_public {base : Addr} {leftScope rightScope : CPU → Crypto.Baseline.BorrowScope}
    {a : Invocation base leftScope} {b : Invocation base rightScope} (same : PublicCall a b) :
    enterScanEvents a.cpu = enterScanEvents b.cpu := by
  have entry : entryEvents a.cpu = entryEvents b.cpu := by
    unfold entryEvents
    rw [(entered_frame_observations a.cpu).2, (entered_frame_observations b.cpu).2, a.pc, b.pc, same.stack]
  exact congrArg₂ List.append entry (setup_events_public (power_frame_pc a.pc) (power_frame_pc b.pc)
    ((power_frame_sp a.cpu).trans ((congrArg (· - 176#64) same.stack).trans (power_frame_sp b.cpu).symm))
    ((power_frame_register a.cpu).2.1.trans (same.source.trans (power_frame_register b.cpu).2.1.symm)))

set_option maxRecDepth 8192 in
theorem body_public {base : Addr} {leftScope rightScope : CPU → Crypto.Baseline.BorrowScope}
    {a : Invocation base leftScope} {b : Invocation base rightScope} (same : PublicCall a b) :
    bodyEvents a.cpu = bodyEvents b.cpu := by
  have argsA := a.scan_registers
  have argsB := b.scan_registers
  have expA : (readyScan a.cpu).reg 18#5 = (exponentInput a.cpu).base := argsA.2.2.2.2.trans (power_frame_register a.cpu).2.2
  have expB : (readyScan b.cpu).reg 18#5 = (exponentInput b.cpu).base := argsB.2.2.2.2.trans (power_frame_register b.cpu).2.2
  have exp := expA.trans (same.exponent.trans expB.symm)
  have eq : exponentAt a.cpu = exponentAt b.cpu := congrArg ExponentWords.ofNat same.bits
  let e := exponentAt a.cpu
  have left : RoundResources base (readyScan a.cpu) e := a.initial_resources
  have right : RoundResources base (readyScan b.cpu) e := by
    change RoundResources base (readyScan b.cpu) (exponentAt a.cpu)
    rw [eq]
    exact b.initial_resources
  have scan := scan_public 255 (by decide) left right argsA.1 argsB.1 argsA.2.1 argsB.2.1 exp
  have sa := scan_for left argsA.1 255 (by decide) argsA.2.1
  have sb := scan_for right argsB.1 255 (by decide) argsB.2.1
  let n := rounds e.value 256
  let s := scanned e 256 (readyScan a.cpu)
  let t := scanned e 256 (readyScan b.cpu)
  have firstEvents : bodyEvents a.cpu = scanEvents e 256 (readyScan a.cpu) ++ loopEventsFor e n s := rfl
  have secondEvents : bodyEvents b.cpu = scanEvents e 256 (readyScan b.cpu) ++ loopEventsFor e n t := by
    unfold bodyEvents roundStart
    rw [← eq]
  rw [firstEvents, secondEvents, scan]
  by_cases zero : n = 0
  · rw [zero, loopEventsFor, loopEventsFor]
  · have bound : n ≤ 256 := rounds_le e.value 256
    have sum : n - 1 + 1 = n := by omega
    have indexS := sa.count (show 0 < n from Nat.pos_of_ne_zero zero)
    have indexT := sb.count (show 0 < n from Nat.pos_of_ne_zero zero)
    have pcS : s.pc = powerBase base + 0x80#64 := by
      have pc : s.pc = powerBase base + (if n = 0 then 0xb2#64 else 0x80#64) := sa.pc
      rwa [if_neg zero] at pc
    have pcT : t.pc = powerBase base + 0x80#64 := by
      have pc : t.pc = powerBase base + (if n = 0 then 0xb2#64 else 0x80#64) := sb.pc
      rwa [if_neg zero] at pc
    have frameStack : (readyScan a.cpu).reg 2#5 = (readyScan b.cpu).reg 2#5 := argsA.2.2.1.trans ((power_frame_sp a.cpu).trans ((congrArg (· - 176#64) same.stack).trans
      ((power_frame_sp b.cpu).symm.trans argsB.2.2.1.symm)))
    have sp := sa.frame.stack.trans (frameStack.trans sb.frame.stack.symm)
    have ex := sa.frame.exp.trans (exp.trans sb.frame.exp.symm)
    have da := sa.frame.output.trans (argsA.2.2.2.1.trans (power_frame_register a.cpu).1)
    have db := sb.frame.output.trans (argsB.2.2.2.1.trans (power_frame_register b.cpu).1)
    have shared : RoundPublic s t := ⟨sp, da.trans (same.destination.trans db.symm), ex⟩
    have values {u v : CPU} {borrow : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base borrow) (origin : u = readyScan c.cpu) (st : ScanFrame u v) :
        (readLimbs v.mem (copyAddress v)).value = encodeValue (originalFr c.cpu) ∧
          (readLimbs v.mem (accumulator v)).value = encodeValue (Fr.powNat (originalFr c.cpu) 0) := by
      rw [st.memory, show copyAddress v = copyAddress u from congrArg (· + 32#64) st.stack,
        show accumulator v = accumulator u from st.stack, origin]
      exact ⟨c.setup_values.2, c.setup_values.1.trans (congrArg encodeValue (Fr.powNat_zero _).symm)⟩
    have va := values a rfl sa.frame
    have vb := values b rfl sb.frame
    have tail : loopEventsFor e (n - 1 + 1) s = loopEventsFor e (n - 1 + 1) t :=
      loop_events_public (n - 1) (by omega) sa.resources sb.resources pcS pcT shared indexS indexT
        (originalFr a.cpu) (originalFr b.cpu) 0 va.1 vb.1 va.2 vb.2
    rw [sum] at tail
    rw [tail]


attribute [local irreducible] bodyOutput copiedOutput readyScan outputCursors

private theorem same_accumulator {s t : CPU} (stack : s.reg 2#5 = t.reg 2#5) :
    (originalAccumulator s).base = (originalAccumulator t).base :=
  congrArg (fun addr => (Crypto.HMACSHA256.regionSlice (Crypto.HMACSHA256.stackRegion addr 256) 80 32).base) stack

private theorem output_public {base : Addr} {leftScope rightScope : CPU → Crypto.Baseline.BorrowScope}
    {a : Invocation base leftScope} {b : Invocation base rightScope} (same : PublicCall a b) :
    outputEvents a.cpu = outputEvents b.cpu := by
  have l := a.body
  have r := b.body
  have pc := l.pc.trans r.pc.symm
  have stack := l.stack.trans ((same_accumulator same.stack).trans r.stack.symm)
  have dest := l.destination.trans (same.destination.trans r.destination.symm)
  have observational : observations outputSetup (bodyOutput a.cpu) = observations outputSetup (bodyOutput b.cpu) := by
    rw [out_cursors_trace, out_cursors_trace, pc]
  obtain ⟨pcA, srcA, dstA, countA, _, _⟩ := output_cursors_effect (bodyOutput a.cpu)
  obtain ⟨pcB, srcB, dstB, countB, _, _⟩ := output_cursors_effect (bodyOutput b.cpu)
  have cursorsCfg (s : CPU) : outputCursors s = run outputSetup (bodyOutput s) := by unfold outputCursors; rfl
  have publicCursors : PublicCopy (outputCursors a.cpu) (outputCursors b.cpu) := by
    rw [cursorsCfg a.cpu, cursorsCfg b.cpu]
    exact ⟨pcA.trans ((congrArg (· + 6#64) pc).trans pcB.symm), srcA.trans (stack.trans srcB.symm),
      dstA.trans (dest.trans dstB.symm), countA.trans countB.symm⟩
  exact congrArg₂ List.append observational (copy_events_public 4 publicCursors)

private theorem power_exit_public {base : Addr} {leftScope rightScope : CPU → Crypto.Baseline.BorrowScope}
    {a : Invocation base leftScope} {b : Invocation base rightScope} (same : PublicCall a b) :
    finishEvents a.cpu = finishEvents b.cpu := by
  have one := a.output_pointer
  have two := b.output_pointer
  have ptr := one.2.trans (a.body.stack.trans ((same_accumulator same.stack).trans
    (two.2.trans b.body.stack).symm))
  unfold finishEvents
  rw [(restored_frame_observations (copiedOutput a.cpu)).2, (restored_frame_observations (copiedOutput b.cpu)).2,
    one.1, two.1, ptr]

theorem serial_events_public {base : Addr} {leftScope rightScope : CPU → Crypto.Baseline.BorrowScope}
    {a : Invocation base leftScope} {b : Invocation base rightScope} (same : PublicCall a b) :
    serialEvents a.cpu = serialEvents b.cpu := by
  unfold serialEvents beforePowerReturnEvents
  rw [setup_prefix_public same, body_public same, output_public same, power_exit_public same]

end Crypto.Kzg.FrPow.RISCV64
