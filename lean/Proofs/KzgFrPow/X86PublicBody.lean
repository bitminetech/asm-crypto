import Proofs.KzgFrPow.X86PublicLoop
import Proofs.KzgFrPow.X86PublicScan
import Proofs.KzgFrPow.X86Body

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

attribute [local irreducible] scanned initialized scanEvents afterBody

structure PublicCall {base : Val} (a b : Invocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  source : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  exponent : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  destination : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  value : exponentAt a.cpu = exponentAt b.cpu
  returnTarget : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

theorem initial_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    RoundPointers (initialized a.cpu) (initialized b.cpu) :=
  ⟨a.setup_pointers.scanSP.trans ((congrArg (fun s => s - 200#64 + 48#64) same.stack).trans b.setup_pointers.scanSP.symm),
    a.setup_pointers.scanExp.trans (same.exponent.trans b.setup_pointers.scanExp.symm)⟩

theorem post_scan_public {base : Val} {authA authB : Authority} {e : ExponentWords} {s t u v : Cpu}
    (scanN : Nat) (scanBound : scanN < 256)
    (resA : RoundResources base authA s e) (resB : RoundResources base authB t e) (shared : RoundPointers s t)
    (foundA : SearchResult base authA e s u (scanN + 1)) (foundB : SearchResult base authB e t v (scanN + 1))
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
    have resU : RoundResources base authA u e :=
      resA.after_control foundA.resources.live foundA.frame.memory foundA.frame.stack foundA.frame.exp
    have resV : RoundResources base authB v e :=
      resB.after_control foundB.resources.live foundB.frame.memory foundB.frame.stack foundB.frame.exp
    have atU : u.rip = base + 0xa1#64 := by simpa only [count, Nat.succ_ne_zero, if_false] using foundA.pc
    have atV : v.rip = base + 0xa1#64 := by simpa only [count, Nat.succ_ne_zero, if_false] using foundB.pc
    have countU : u.regs.get .r12 = BitVec.ofNat 64 n := by
      simpa only [count, Nat.succ_sub_one] using foundA.count (by rw [count]; omega)
    have countV : v.regs.get .r12 = BitVec.ofNat 64 n := by
      simpa only [count, Nat.succ_sub_one] using foundB.count (by rw [count]; omega)
    have pub : RoundPointers u v :=
      ⟨foundA.frame.stack.trans (shared.stack.trans foundB.frame.stack.symm),
        foundA.frame.exp.trans (shared.exponent.trans foundB.frame.exp.symm)⟩
    have srcU : (readLimbs u.mem (copyAddress u)).value = encodeValue (a) := by
      rw [show u.mem = _ from foundA.frame.memory, show copyAddress u = _ from congrArg (· + 32#64) foundA.frame.stack]
      exact inputA
    have srcV : (readLimbs v.mem (copyAddress v)).value = encodeValue (b) := by
      rw [show v.mem = _ from foundB.frame.memory, show copyAddress v = _ from congrArg (· + 32#64) foundB.frame.stack]
      exact inputB
    have initU : (readLimbs u.mem (accumulator u)).value = encodeValue Fr.one := by
      rw [show u.mem = _ from foundA.frame.memory, show accumulator u = _ from foundA.frame.stack]
      exact oneA
    have initV : (readLimbs v.mem (accumulator v)).value = encodeValue Fr.one := by
      rw [show v.mem = _ from foundB.frame.memory, show accumulator v = _ from foundB.frame.stack]
      exact oneB
    exact resU.loop_public resV atU atV pub n fits countU countV a b Fr.one Fr.one srcU srcV initU initV

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem body_public_core {base : Val} {authA authB : Authority} {e : ExponentWords} {s t : Cpu} (scanN : Nat) (scanBound : scanN < 256)
    (resA : RoundResources base authA s e) (resB : RoundResources base authB t e) (shared : RoundPointers s t)
    (pcA : s.rip = base + 0x83#64) (pcB : t.rip = base + 0x83#64)
    (countA : s.regs.get .r12 = BitVec.ofNat 64 scanN) (countB : t.regs.get .r12 = BitVec.ofNat 64 scanN)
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

theorem body_events_public {base : Val} {a b : Invocation base} (same : PublicCall a b) :
    callerBodyEvents a.cpu = callerBodyEvents b.cpu := by
  unfold callerBodyEvents bodyEvents scanOutput
  rw [← same.value]
  exact body_public_core 255 (by decide) a.initial_resources (same.value.symm ▸ b.initial_resources) (initial_public same)
    a.setup_pointers.scanPC b.setup_pointers.scanPC a.setup_pointers.scanIndex b.setup_pointers.scanIndex
    (originalFr a.cpu) (originalFr b.cpu) a.setup_values.2 b.setup_values.2 a.setup_values.1 b.setup_values.1

end Crypto.Kzg.FrPow.X86_64
