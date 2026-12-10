import Proofs.BlsFpPow.X86StandardRoundPointers

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open EthLib.Cryptography.Bls (Fp)

def multipliedByDigit (base : Val) (s : Cpu) : Cpu :=
  productOutput base 5 (execute roundPointers s)

def multiplyEvents (base : Val) (s : Cpu) :=
  publicEvents roundPointers s ++ productEvents base 5 (execute roundPointers s)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem accumulator_multiply_exact {base : Val} (c : Invocation false base) {s : Cpu} (power : Nat) (i : Fin 16)
    (positive : 0 < i.val) (current : Accumulator c s power)
    (digit : s.regs.get .rax = BitVec.ofNat 64 i.val)
    (pc : s.rip = base + 525#64) (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    Native false base c.authority s (multiplyEvents base s) (multipliedByDigit base s) ∧
      ActiveAccumulator c (multipliedByDigit base s) 1 (power + i.val) ∧
      (multipliedByDigit base s).rip = base + 548#64 ∧
      (multipliedByDigit base s).regs.get .r12 = s.regs.get .r12 ∧
      ProductOperands c 5 (execute roundPointers s) 1 0 (digitSlot i) ∧
      (execute roundPointers s).rip = callAddress base 5 ∧
      Crypto.BlsFpMul.X86_64.StandardCall.Inputs (entryState false base 5 (execute roundPointers s)) (calleeBase false base) := by
  let t := execute roundPointers s
  have setup := multiply_pointers s i current.frame.active digit
  have kept := current.frame.move setup.active setup.memory
    (setup.other .rsp (by decide) (by decide) (by decide) (by decide))
    (setup.other .rbx (by decide) (by decide) (by decide) (by decide))
    (setup.other .rbp (by decide) (by decide) (by decide) (by decide))
  have entry := current.active.move kept setup.memory
  have src : t.regs.get .rdi = (slot c.cpu 0).base := by
    rw [setup.left, current.frame.stack, slot_address]
    simp
  have dst : t.regs.get .rdx = (slot c.cpu 1).base := by
    rw [setup.output, current.frame.stack, slot_address]
    rfl
  have rhs : t.regs.get .rsi = (slot c.cpu (digitSlot i)).base := by
    rw [setup.right, current.frame.stack, digit_slot]
  have room : (slotWords c.cpu t (digitSlot i)).value < Crypto.BlsFpNeg.modulus := by
    rw [entry.entries i positive]
    exact (Fp.powNat (fpInput c) i.val).lt
  have args := product_operands c 5 1 0 (digitSlot i) kept.active kept.stack dst src rhs kept.external room
  have atCall : t.rip = callAddress base 5 := by
    rw [setup.pc, pc, callAddress, BitVec.add_assoc]
    rfl
  have before := replay_fragment_events (round_pointer_checked false) pc code c.wrapperRights
    (round_pointer_grants c.authority s) kept.active
  have different : (1 : Slot) ≠ digitSlot i := by
    intro eq
    have eqv := congrArg Fin.val eq
    change 1 = i.val + 1 at eqv
    omega
  obtain ⟨_, multiplication, result, inputs⟩ := execute_product_exact c 5 1 0 (digitSlot i)
    (by decide) different args atCall (before.keeps_code c.wrapperRights code) (before.keeps_code c.productRights child)
  have done := ActiveAccumulator.product entry (by decide) args result (entry.entries i positive)
  refine ⟨(Native.ofWrapper before).append multiplication, done.1, ?_,
    done.2.trans (setup.other .r12 (by decide) (by decide) (by decide) (by decide)), args, atCall, inputs⟩
  rw [multipliedByDigit, result.returnPC, returnAddress, callAddress, BitVec.add_assoc]
  rfl

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
