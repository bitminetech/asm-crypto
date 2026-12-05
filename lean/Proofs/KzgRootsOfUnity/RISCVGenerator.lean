import Proofs.KzgRootsOfUnity.RISCVLinked
import Proofs.KzgFrFromU64.RISCVEqual
import Proofs.KzgRootsOfUnity.Reference

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement)
open Crypto.Baseline (BorrowScope)
open Crypto.Kzg.FrFromU64.RISCV64 (Invocation Path native_path finished multiplied result_words result_of_schedule
  prepared localRegion stackRegion outputRegion)
open Crypto.Kzg.FrMul.RISCV64 (save_outside)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

def generatorEvents (s : CPU) :=
  (Crypto.Poly1305.RISCV64.observations Crypto.Kzg.FrFromU64.RISCV64.transfer s ++
    Crypto.Poly1305.RISCV64.observations Crypto.Kzg.FrMul.RISCV64.program (Crypto.Kzg.FrFromU64.RISCV64.called s)) ++
    Crypto.Poly1305.RISCV64.observations Crypto.Kzg.FrFromU64.RISCV64.afterCall (multiplied s)

structure Generator (base : Addr) (s out : CPU) : Prop where
  path : ∃ events : List (List Access), events.length ≤ 1000 ∧ LinkedReplay base s events out ∧ events = generatorEvents s
  value : (readLimbs out.mem (s.reg 10#5)).value = encodeValue generator
  returns : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (Crypto.Kzg.FrFromU64.RISCV64.savedReg i) =
    s.reg (Crypto.Kzg.FrFromU64.RISCV64.savedReg i)
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  frame : ∀ p, ¬(stackRegion s).Contains p → ¬(outputRegion s).Contains p → out.mem.cells p = s.mem.cells p

private theorem generator_multiply_placed (base : Addr) :
    Crypto.Kzg.FrFromU64.RISCV64.multiplyBase (fromU64Base base) = multiplyBase base := by
  rw [Crypto.Kzg.FrFromU64.RISCV64.multiplyBase, fromU64Base, multiplyBase, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16000 in
theorem generate {base : Addr} {borrow : CPU → BorrowScope} (c : Invocation (fromU64Base base) borrow)
    (seven : c.cpu.reg 11#5 = 7#64) (code : LinkedCodeLoaded base c.cpu.mem) :
    Generator base c.cpu (finished c.cpu) := by
  obtain ⟨words, result⟩ := c.native_mul
  obtain ⟨front, body, finish, proof⟩ := native_path c words result
  have first := of_generator proof.wrapper
  have inside := of_product (first.keeps_code code)
    (by simpa only [generator_multiply_placed] using proof.inner)
  have last := of_generator proof.tail
  have agreement := BorrowAgreement.refl (Crypto.Kzg.FrFromU64.RISCV64.scope (fromU64Base base) c.cpu).protected (finished c.cpu)
  have summarized := result_of_schedule c proof result agreement
  refine ⟨⟨_, ?_, (first.append inside).append last, ?_⟩, ?_, summarized.pc, summarized.sp,
    summarized.calleeSaved, summarized.fixed, ?_⟩
  · simp only [List.length_append, proof.wrapper.event_count, proof.inner.event_count, proof.tail.event_count]
    decide +kernel
  · unfold generatorEvents
    rw [← proof.wrapper.observations_eq, ← proof.inner.observations_eq, ← proof.tail.observations_eq]
  · have expected : Crypto.Kzg.FrFromU64.referenceBytes (c.cpu.reg 11#5) = toLE 32 (encodeValue generator) := by
      rw [seven]
      decide +kernel
    have values := congrArg ofLE (summarized.bytes.trans expected)
    have actual_lt : (readLimbs (finished c.cpu).mem (outputRegion c.cpu).base).value < 256 ^ 32 :=
      (readLimbs (finished c.cpu).mem (outputRegion c.cpu).base).value_lt
    have expected_lt : encodeValue generator < 256 ^ 32 :=
      (Crypto.Kzg.FrInverse.encoded_canonical _).trans (by decide +kernel)
    simpa only [Crypto.Kzg.FrFromU64.RISCV64.encode, ofLE_toLE, Nat.mod_eq_of_lt actual_lt,
      Nat.mod_eq_of_lt expected_lt] using values
  · intro p noStack noOutput
    have noChild : ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion (Crypto.Kzg.FrFromU64.RISCV64.called c.cpu)).Contains p :=
      fun h => noStack (c.nested_region.2 p h)
    have noLocal : ¬(localRegion c.cpu).Contains p := fun h => noStack (c.local_region.2 p h)
    have addr : (Crypto.Kzg.FrFromU64.RISCV64.called c.cpu).reg 10 = (outputRegion c.cpu).base :=
      (prepared c).output
    rw [c.finished_memory, result.memory, addr, writeLimbs, writeWords_outside _ _ _ _ _
      (caller_outside_delta _ c.outputValid _ noOutput), save_outside _ c.nested_region.1 _ noChild]
    exact (prepared c).outside p (caller_outside_delta _ c.local_region.1 _ noLocal)

theorem generator_events_public {base : Addr} {leftScope rightScope : CPU → BorrowScope}
    {a : Invocation (fromU64Base base) leftScope} {b : Invocation (fromU64Base base) rightScope}
    (same : Crypto.Kzg.FrFromU64.RISCV64.SamePublic a b) :
    generatorEvents a.cpu = generatorEvents b.cpu := by
  obtain ⟨wA, ranA⟩ := a.native_mul
  obtain ⟨wB, ranB⟩ := b.native_mul
  have pc := (a.mul_pc wA ranA).trans (b.mul_pc wB ranB).symm
  have sp := ranA.stack.trans ((prepared a).sp.trans ((congrArg (· - 144#64) same.1).trans
    ((prepared b).sp.symm.trans ranB.stack.symm)))
  unfold generatorEvents
  rw [Crypto.Kzg.FrFromU64.RISCV64.first_trace same, Crypto.Kzg.FrFromU64.RISCV64.mul_trace same,
    Crypto.Kzg.FrFromU64.RISCV64.tail_trace _ _ pc sp]

end Crypto.Kzg.RootsOfUnity.RISCV64
