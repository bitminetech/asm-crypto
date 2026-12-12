import Proofs.KzgFrPow.RISCVPublicLoop
import Proofs.KzgFrPow.RISCVPublicScan

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

attribute [local irreducible] scanned readyScan scanEvents roundResult

theorem initial_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    RoundPublic (readyScan a.cpu) (readyScan b.cpu) := by
  obtain ⟨_, _, spA, dstA, expA⟩ := a.scan_registers
  obtain ⟨_, _, spB, dstB, expB⟩ := b.scan_registers
  refine ⟨(spA.trans (power_frame_sp a.cpu)).trans ((congrArg (· - 208#64) same.stack).trans
    (spB.trans (power_frame_sp b.cpu)).symm), ?_, ?_⟩
  · exact (dstA.trans (power_frame_reg _ _ (by decide))).trans
      (same.destination.trans (dstB.trans (power_frame_reg _ _ (by decide))).symm)
  · exact (expA.trans (power_frame_reg _ _ (by decide))).trans
      (same.exponent.trans (expB.trans (power_frame_reg _ _ (by decide))).symm)

theorem post_scan_public {base : Addr} {e : ExponentWords} {s t u v : CPU}
    (scanN : Nat) (scanBound : scanN < 256)
    (resA : RoundResources base s e) (resB : RoundResources base t e) (shared : RoundPublic s t)
    (foundA : SearchResult base e s u (scanN + 1)) (foundB : SearchResult base e t v (scanN + 1))
    (a b : Fr)
    (inputA : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (inputB : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (oneA : (readLimbs s.mem (accumulator s)).value = encodeValue Fr.one)
    (oneB : (readLimbs t.mem (accumulator t)).value = encodeValue Fr.one) :
    loopEventsFor e (rounds e.value (scanN + 1)) u = loopEventsFor e (rounds e.value (scanN + 1)) v := by
  cases count : rounds e.value (scanN + 1) with
  | zero => rfl
  | succ n =>
    have fits : n < 256 := by have span := rounds_le e.value (scanN + 1); rw [count] at span; omega
    have resU : RoundResources base u e :=
      resA.after_control foundA.frame.memory foundA.frame.stack foundA.frame.exp
    have resV : RoundResources base v e :=
      resB.after_control foundB.frame.memory foundB.frame.stack foundB.frame.exp
    have atU : u.pc = base + 0x80#64 := by simpa only [count, Nat.succ_ne_zero, if_false] using foundA.pc
    have atV : v.pc = base + 0x80#64 := by simpa only [count, Nat.succ_ne_zero, if_false] using foundB.pc
    have countU : u.reg 19#5 = BitVec.ofNat 64 n := by
      simpa only [count, Nat.succ_sub_one] using foundA.count (by rw [count]; omega)
    have countV : v.reg 19#5 = BitVec.ofNat 64 n := by
      simpa only [count, Nat.succ_sub_one] using foundB.count (by rw [count]; omega)
    have pub : RoundPublic u v :=
      ⟨foundA.frame.stack.trans (shared.stack.trans foundB.frame.stack.symm),
        foundA.frame.output.trans (shared.destination.trans foundB.frame.output.symm),
        foundA.frame.exp.trans (shared.exponent.trans foundB.frame.exp.symm)⟩
    have srcU : (readLimbs u.mem (copyAddress u)).value = encodeValue (a) := by
      rw [show u.mem = _ from foundA.frame.memory, show copyAddress u = _ from congrArg (· + 32#64) foundA.frame.stack]
      exact inputA
    have srcV : (readLimbs v.mem (copyAddress v)).value = encodeValue (b) := by
      rw [show v.mem = _ from foundB.frame.memory, show copyAddress v = _ from congrArg (· + 32#64) foundB.frame.stack]
      exact inputB
    have initU : (readLimbs u.mem (accumulator u)).value = encodeValue (Fr.powNat (a) 0) := by
      rw [show u.mem = _ from foundA.frame.memory, show accumulator u = _ from foundA.frame.stack, Fr.powNat_zero]
      exact oneA
    have initV : (readLimbs v.mem (accumulator v)).value = encodeValue (Fr.powNat (b) 0) := by
      rw [show v.mem = _ from foundB.frame.memory, show accumulator v = _ from foundB.frame.stack, Fr.powNat_zero]
      exact oneB
    exact loop_events_public n fits resU resV atU atV pub countU countV _ _ 0 srcU srcV initU initV

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem body_public_core {base : Addr} {e : ExponentWords} {s t : CPU} (scanN : Nat) (scanBound : scanN < 256)
    (resA : RoundResources base s e) (resB : RoundResources base t e) (shared : RoundPublic s t)
    (pcA : s.pc = base + 0x60#64) (pcB : t.pc = base + 0x60#64)
    (countA : s.reg 19#5 = BitVec.ofNat 64 scanN) (countB : t.reg 19#5 = BitVec.ofNat 64 scanN)
    (a b : Fr)
    (inputA : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (inputB : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (oneA : (readLimbs s.mem (accumulator s)).value = encodeValue Fr.one)
    (oneB : (readLimbs t.mem (accumulator t)).value = encodeValue Fr.one) :
    scanEvents e (scanN + 1) s ++ loopEventsFor e (rounds e.value (scanN + 1)) (scanned e (scanN + 1) s) =
      scanEvents e (scanN + 1) t ++ loopEventsFor e (rounds e.value (scanN + 1)) (scanned e (scanN + 1) t) := by
  have pubScan := scan_public scanN scanBound resA.scan resB.scan pcA pcB countA countB shared.exponent
  have foundA := scan_for resA.scan pcA scanN scanBound countA
  have foundB := scan_for resB.scan pcB scanN scanBound countB
  exact congrArg₂ List.append pubScan
    (post_scan_public scanN scanBound resA resB shared foundA foundB a b inputA inputB oneA oneB)

theorem body_events_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    callerBodyEvents a.cpu = callerBodyEvents b.cpu := by
  unfold callerBodyEvents
  rw [← same.value]
  exact body_public_core 255 (by decide) a.initial_resources (same.value.symm ▸ b.initial_resources) (initial_public same)
    a.scan_registers.1 b.scan_registers.1 a.scan_registers.2.1 b.scan_registers.2.1
    (originalFr a.cpu) (originalFr b.cpu) a.setup_values.2 b.setup_values.2 a.setup_values.1 b.setup_values.1

end Crypto.Kzg.FrPow.RISCV64
