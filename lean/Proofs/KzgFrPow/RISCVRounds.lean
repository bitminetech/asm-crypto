import Proofs.KzgFrPow.RISCVRoundStep

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse (encodeValue encode_mul appendBit bitsFromHigh updatePower update_power)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def runRoundsFor (e : ExponentWords) : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => runRoundsFor e n (roundResult s (e.value.testBit n))

def loopEventsFor (e : ExponentWords) : Nat → CPU → List (List Access)
  | 0, _ => []
  | n + 1, s =>
    roundEvents s (e.value.testBit n) ++ loopEventsFor e n (roundResult s (e.value.testBit n))

theorem round_value (a : Fr) (pow : Nat) (b : Bool) :
    encodeValue (if b then (Fr.powNat a pow * Fr.powNat a pow) * a else Fr.powNat a pow * Fr.powNat a pow) =
      encodeValue (Fr.powNat a (appendBit pow b)) := by
  rw [← update_power]
  unfold updatePower
  rw [encode_mul]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, encode_mul]

structure LoopResult (base : Addr) (s t : CPU) (bits : Nat) (a : Fr) (consumed : Nat) (e : ExponentWords) : Prop where
  trace : LinkedReplay base s (loopEventsFor e bits s) t
  resources : RoundResources base t e
  frame : RoundFrame s t
  pc : t.pc = base + 0xce#64
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  input : (readLimbs t.mem (copyAddress t)).value = encodeValue a
  exponent : (readLimbs t.mem (accumulator t)).value =
    encodeValue (Fr.powNat a ((bitsFromHigh e.value bits).foldl appendBit consumed))

set_option maxRecDepth 8192 in
theorem RoundResources.loop {e : ExponentWords} {base : Addr} {s : CPU} (resources : RoundResources base s e)
    (n : Nat) (fits : n < 256)
    (pc : s.pc = base + 0x80#64)
    (counter : s.reg 19#5 = BitVec.ofNat 64 n)
    (a : Fr) (consumed : Nat)
    (input : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (current : (readLimbs s.mem (accumulator s)).value = encodeValue (Fr.powNat a consumed)) :
    LoopResult base s (runRoundsFor e (n + 1) s) (n + 1) a consumed e := by
  induction n generalizing s consumed with
  | zero =>
    have last := resources.step pc (⟨0, by decide⟩ : Fin 256) a (Fr.powNat a consumed) counter input current
    have value := last.result.trans (round_value a consumed (e.value.testBit 0))
    exact ⟨by simpa only [loopEventsFor, List.append_nil] using last.path, last.resources, last.frame, last.pc, last.stack, last.destination, last.source, value⟩
  | succ n recurse =>
    let index : Fin 256 := ⟨n + 1, by omega⟩
    let mid := roundResult s (e.value.testBit (n + 1))
    have first := resources.step pc index a (Fr.powNat a consumed) counter input current
    have num : (readLimbs mid.mem (accumulator mid)).value =
        encodeValue (Fr.powNat a (appendBit consumed (e.value.testBit (n + 1)))) :=
      first.result.trans (round_value a consumed (e.value.testBit (n + 1)))
    have next : mid.pc = base + 0x80#64 := by
      have moved : mid.pc = base + (if n + 1 = 0 then 0xce#64 else 0x80#64) := first.pc
      simpa using moved
    have nextCount : mid.reg 19#5 = BitVec.ofNat 64 n := by
      have counted : mid.reg 19#5 = BitVec.ofNat 64 (n + 1) - 1#64 := first.counter
      rw [counted, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have tail := recurse first.resources (by omega) next nextCount _ first.source num
    exact ⟨first.path.append tail.trace, tail.resources, first.frame.trans tail.frame first.stack, tail.pc, tail.stack.trans first.stack,
      tail.destination.trans first.destination, tail.input, tail.exponent⟩

end Crypto.Kzg.FrPow.RISCV64
