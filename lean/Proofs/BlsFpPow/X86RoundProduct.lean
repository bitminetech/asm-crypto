import Proofs.BlsFpPow.X86AccumulatorProduct

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open EthLib.Cryptography.Bls (Fp)

def multipliedByDigit (base : Val) (s : Cpu) : Cpu :=
  productOutput base 5 (execute multiplyPointers s)

def multiplyEvents (base : Val) (s : Cpu) : List Event :=
  publicEvents multiplyPointers s ++ productEvents base 5 (execute multiplyPointers s)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem accumulator_multiply_exact {base : Val} (c : Invocation base) {s : Cpu} (power : Nat) (i : Fin 16)
    (current : Accumulator c s power) (digit : s.regs.get .rax = BitVec.ofNat 64 i.val)
    (pc : s.rip = base + BitVec.ofNat 64 521) (code : loaded x86Instructions base s)
    (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    Native base c.authority s (multiplyEvents base s) (multipliedByDigit base s) ∧
      Accumulator c (multipliedByDigit base s) (power + i.val) ∧
      (multipliedByDigit base s).rip = base + 543#64 ∧
      (multipliedByDigit base s).regs.get .r12 = s.regs.get .r12 ∧
      ProductOperands c 5 (execute multiplyPointers s) 0 0 (digitSlot i) ∧
      (execute multiplyPointers s).rip = callAddress base 5 ∧
      Crypto.BlsFpMul.X86_64.Inputs (entryState base 5 (execute multiplyPointers s)) (calleeBase base) := by
  let t := execute multiplyPointers s
  have setup := multiply_pointers s i current.frame.active digit
  have kept := current.frame.move setup.active setup.memory
    (setup.other .rsp (by decide) (by decide) (by decide) (by decide))
    (setup.other .rbx (by decide) (by decide) (by decide) (by decide))
    (setup.other .rbp (by decide) (by decide) (by decide) (by decide))
  have entry := current.move kept setup.memory
  have dst : s.regs.get .rsp = (slot c.cpu 0).base := by
    rw [current.frame.stack, slot_address, show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, BitVec.add_zero]
  have rhs : t.regs.get .rdx = (slot c.cpu (digitSlot i)).base := by
    rw [setup.right, current.frame.stack, digit_slot]
  have room : (slotWords c.cpu t (digitSlot i)).value < Crypto.BlsFpNeg.modulus := by
    rw [entry.entries i]
    exact (Fp.powNat (fpInput c) i.val).lt
  have args := product_operands c 5 0 0 (digitSlot i) setup.active kept.stack
    (setup.output.trans dst) (setup.left.trans dst) rhs kept.external room
  have atCall : t.rip = callAddress base 5 := by
    rw [setup.pc, pc, BitVec.add_assoc]
    rfl
  have before := replay_fragment_events digit_pointer_sites.2 pc code c.wrapperRights
    (digit_pointer_grants c.authority s).2 setup.active
  obtain ⟨_, multiplication, result, inputs⟩ := execute_product_exact c 5 0 0 (digitSlot i) args atCall
    (before.keeps_code c.wrapperRights code) (before.keeps_code c.productRights child)
  have done := entry.product args result (entry.entries i)
  refine ⟨(Native.ofWrapper before).append multiplication, done.1, ?_,
    done.2.trans (setup.other .r12 (by decide) (by decide) (by decide) (by decide)), args, atCall, inputs⟩
  rw [multipliedByDigit, result.returnPC, returnAddress, callAddress, BitVec.add_assoc]
  rfl

theorem accumulator_multiply {base : Val} (c : Invocation base) {s : Cpu} (power : Nat) (i : Fin 16)
    (current : Accumulator c s power) (digit : s.regs.get .rax = BitVec.ofNat 64 i.val)
    (pc : s.rip = base + BitVec.ofNat 64 521) (code : loaded x86Instructions base s)
    (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    ∃ events, Native base c.authority s events (multipliedByDigit base s) ∧
      Accumulator c (multipliedByDigit base s) (power + i.val) ∧
      (multipliedByDigit base s).rip = base + 543#64 ∧
      (multipliedByDigit base s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨run, readout, position, count, _⟩ := accumulator_multiply_exact c power i current digit pc code child
  exact ⟨_, run, readout, position, count⟩

def squares (base : Val) (s : Cpu) : Nat → Cpu
  | 0 => s
  | k + 1 => squared base ⟨k % 4, Nat.mod_lt _ (by decide)⟩ (squares base s k)

theorem square_prefix {base : Val} (c : Invocation base) {s : Cpu} (power : Nat)
    (start : Accumulator c s power) (pc : s.rip = base + 426#64)
    (code : loaded x86Instructions base s) (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s)
    (k : Nat) (bound : k ≤ 4) :
    ∃ events, Native base c.authority s events (squares base s k) ∧
      Accumulator c (squares base s k) (power * 2 ^ k) ∧
      (squares base s k).rip = base + BitVec.ofNat 64 (426 + 17 * k) ∧
      (squares base s k).regs.get .r12 = s.regs.get .r12 := by
  induction k with
  | zero => simpa [squares] using
      (show ∃ events, Native base c.authority s events s ∧ Accumulator c s power ∧
        s.rip = base + 426#64 ∧ s.regs.get .r12 = s.regs.get .r12 from ⟨[], .done _, start, pc, rfl⟩)
  | succ k ih =>
    obtain ⟨_, before, prior, atSquare, index⟩ := ih (by omega)
    let j : SquareSite := ⟨k % 4, Nat.mod_lt _ (by decide)⟩
    have position : squareOffset j = 426 + 17 * k := by
      change 426 + 17 * (k % 4) = _
      rw [Nat.mod_eq_of_lt (by omega : k < 4)]
    obtain ⟨_, next, acc, atNext, count⟩ := accumulator_square c j (power * 2 ^ k) prior
      (by rw [position]; exact atSquare) (before.keeps_code c.wrapperRights code) (before.keeps_code c.productRights child)
    refine ⟨_, before.append next, ?_, ?_, count.trans index⟩
    · rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact acc
    · have offset : 426 + 17 * (k + 1) = squareOffset j + 17 := by rw [position]; omega
      rw [offset]
      exact atNext

end Crypto.BlsFpPow.X86_64
