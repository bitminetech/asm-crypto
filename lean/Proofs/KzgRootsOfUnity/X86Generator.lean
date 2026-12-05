import Proofs.KzgRootsOfUnity.X86Linked
import Proofs.KzgFrFromU64.X86Path
import Proofs.KzgRootsOfUnity.Reference

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView_read64 platformState)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrFromU64.X86_64 (Invocation outputRegion answer finished stack)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

structure Generator (base : Val) (authority : Authority) (s out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ 1000 ∧ LinkedReplay base authority s events out
  value : (readLimbs out.mem (s.regs.get .rdi)).value = encodeValue generator
  returns : out.rip = s.mem.readSize .q (stack s)
  stack : out.regs.get .rsp = (stack s) + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : out.ms = none
  platform : platformState out = platformState s

attribute [local irreducible] finished

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem generate {base : Val} {borrow : Cpu → BorrowScope} (c : Invocation (fromU64Base base) borrow)
    (seven : c.cpu.regs.get .rsi = 7#64) : Generator base c.authority c.cpu (finished c.cpu) := by
  obtain ⟨early, middle, late, ran⟩ := c.path
  have returns := c.return_facts
  have word (i : Fin 4) :
      (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        Crypto.Kzg.FrMul.X86_64.outputWord (answer c.cpu) i.val := by
    rw [returns.memory, byteView_read64, c.mul_result.memory, c.ready.destination]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have low := word 0
  have midLow := word 1
  have midHigh := word 2
  have high := word 3
  have data : readLimbs (finished c.cpu).mem (outputRegion c.cpu).base = answer c.cpu := by
    simp only [Crypto.Kzg.FrMul.X86_64.outputWord, Fin.val_zero, Fin.val_one, Nat.mul_zero,
      BitVec.add_zero] at low midLow midHigh high
    change (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + 16#64) = (answer c.cpu).midHigh at midHigh
    change (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + 24#64) = (answer c.cpu).high at high
    change (finished c.cpu).mem.readSize .q ((outputRegion c.cpu).base + 8#64) = (answer c.cpu).midLow at midLow
    simp only [readLimbs, ← byteView_read64, low, midLow, midHigh, high]
  have expected : Crypto.Kzg.FrFromU64.referenceBytes (c.cpu.regs.get .rsi) = toLE 32 (encodeValue generator) := by
    rw [seven]
    decide +kernel
  have values := congrArg ofLE (c.mul_value.trans expected)
  have fit : (answer c.cpu).value < 256 ^ 32 := (answer c.cpu).value_lt
  have wanted : encodeValue generator < 256 ^ 32 := (Crypto.Kzg.FrInverse.encoded_canonical _).trans (by decide +kernel)
  have natural : (answer c.cpu).value = encodeValue generator := by
    simpa only [ofLE_toLE, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt wanted] using values
  refine ⟨⟨_, ?_, of_generator ran.linked⟩, (congrArg Words.value data).trans natural,
    returns.pc, returns.stack, returns.saved, returns.live, ran.linked.keeps_platform⟩
  simp only [List.length_append, ran.entry.event_count, ran.child.event_count, ran.tail.event_count]
  change _ + 1 + _ + _ ≤ 1000
  decide +kernel

end Crypto.Kzg.RootsOfUnity.X86_64
