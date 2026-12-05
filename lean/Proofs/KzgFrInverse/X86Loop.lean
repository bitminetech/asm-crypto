import Proofs.KzgFrInverse.X86RoundStep

noncomputable section

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.X86_64 (Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def runRoundsFor (e : ExponentWords) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => runRoundsFor e n (afterRound s (e.value.testBit n))

def loopEventsFor (e : ExponentWords) : Nat → Cpu → List Event
  | 0, _ => []
  | n + 1, s =>
    roundEvents s (e.value.testBit n) ++ loopEventsFor e n (afterRound s (e.value.testBit n))

abbrev runRounds := runRoundsFor inverseWords
abbrev loopEvents := loopEventsFor inverseWords

theorem round_value (a : Fr) (pow : Nat) (b : Bool) :
    encodeValue (if b then (Fr.powNat a pow * Fr.powNat a pow) * a else Fr.powNat a pow * Fr.powNat a pow) =
      encodeValue (Fr.powNat a (appendBit pow b)) := by
  rw [← update_power]
  unfold updatePower
  rw [encode_mul]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, encode_mul]

structure LoopResult (base : Val) (auth : Authority) (s t : Cpu) (bits : Nat) (a : Fr) (consumed : Nat) (e : ExponentWords := inverseWords) : Prop where
  trace : LinkedReplay base auth s (loopEventsFor e bits s) t
  resources : RoundResources base auth t e
  frame : RoundFrame s t
  pc : t.rip = powerBase base + 0xe0#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  exponent : (readLimbs t.mem (accumulator t)).value =
    encodeValue (Fr.powNat a ((bitsFromHigh e.value bits).foldl appendBit consumed))

set_option maxRecDepth 8192 in
theorem RoundResources.loop {base : Val} {auth : Authority} {s : Cpu} {e : ExponentWords} (resources : RoundResources base auth s e)
    (n : Nat) (fits : n < 256)
    (pc : s.rip = powerBase base + 0xa1#64)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 n)
    (a : Fr) (consumed : Nat)
    (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (current : (readLimbs s.mem (accumulator s)).value = encodeValue (Fr.powNat a consumed)) :
    LoopResult base auth s (runRoundsFor e (n + 1) s) (n + 1) a consumed e := by
  induction n generalizing s consumed with
  | zero =>
    have last := resources.step pc (⟨0, by decide⟩ : Fin 256) a (Fr.powNat a consumed) counter input current
    have value := last.value.trans (round_value a consumed (e.value.testBit 0))
    exact ⟨by simpa only [loopEventsFor, List.append_nil] using last.trace, last.resources, last.frame, last.pc, last.stack, last.destination, last.input, value⟩
  | succ n recurse =>
    let index : Fin 256 := ⟨n + 1, by omega⟩
    let mid := afterRound s (e.value.testBit (n + 1))
    have first := resources.step pc index a (Fr.powNat a consumed) counter input current
    have num : (readLimbs mid.mem (accumulator mid)).value =
        encodeValue (Fr.powNat a (appendBit consumed (e.value.testBit (n + 1)))) :=
      first.value.trans (round_value a consumed (e.value.testBit (n + 1)))
    have next : mid.rip = powerBase base + 0xa1#64 := by
      have moved : mid.rip = powerBase base + (if n + 1 = 0 then 0xe0#64 else 0xa1#64) := first.pc
      simpa using moved
    have nextCount : mid.regs.get .r12 = BitVec.ofNat 64 n := by
      have counted : mid.regs.get .r12 = BitVec.ofNat 64 (n + 1) - 1#64 := first.count
      rw [counted, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have tail := recurse first.resources (by omega) next nextCount _ first.input num
    exact ⟨first.trace.append tail.trace, tail.resources, first.frame.trans tail.frame first.stack, tail.pc, tail.stack.trans first.stack,
      tail.destination.trans first.destination, tail.input, tail.exponent⟩

theorem RoundResources.power_result {base : Val} {auth : Authority} {s : Cpu} (resources : RoundResources base auth s)
    (pc : s.rip = powerBase base + 0xa1#64) (count : s.regs.get .r12 = 254#64)
    (a : Fr) (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (one : (readLimbs s.mem (accumulator s)).value = encodeValue Fr.one) :
    let out := runRounds 255 s
    LinkedReplay base auth s (loopEvents 255 s) out ∧ RoundResources base auth out ∧ RoundFrame s out ∧ out.rip = powerBase base + 0xe0#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbx = s.regs.get .rbx ∧
      (readLimbs out.mem (accumulator out)).value = encodeValue (Fr.inverse a) := by
  have initialized : (readLimbs s.mem (accumulator s)).value = encodeValue (Fr.powNat a 0) :=
    one.trans (congrArg encodeValue (Fr.powNat_zero a).symm)
  have ran := resources.loop 254 (by decide) pc count a 0 input initialized
  have power : (readLimbs (runRounds 255 s).mem (accumulator (runRounds 255 s))).value =
      encodeValue (Fr.powNat a (inverseBits.foldl appendBit 0)) := ran.exponent
  rw [inverse_exponent_bits.2.2.2, ← inverse_power] at power
  exact ⟨ran.trace, ran.resources, ran.frame, ran.pc, ran.stack, ran.destination, power⟩

end Crypto.Kzg.FrInverse.X86_64
