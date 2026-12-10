import Proofs.BlsFpPow.X86StandardSquarePointers

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open EthLib.Cryptography.Bls (Fp)

private theorem square_grants (a : Authority) (s : Cpu) (j : SquareSite) : DataGrants a (squareArgs j) s := by
  fin_cases j <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def squared (base : Val) (site : SquareSite) (s : Cpu) : Cpu :=
  productOutput base (squareSite site) (execute (squareArgs site) s)

def squareEvents (base : Val) (site : SquareSite) (s : Cpu) : List Event :=
  publicEvents (squareArgs site) s ++ productEvents base (squareSite site) (execute (squareArgs site) s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem accumulator_square_exact {base : Val} (c : Invocation false base) {s : Cpu} (site : SquareSite) (power : Nat)
    (current : ActiveAccumulator c s (squareSource site) power) (pc : s.rip = base + BitVec.ofNat 64 (squareOffset site))
    (code : loaded (instructions false) base s) (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    Native false base c.authority s (squareEvents base site s) (squared base site s) ∧
      ActiveAccumulator c (squared base site s) (squareDest site) (power * 2) ∧
      (squared base site s).rip = base + BitVec.ofNat 64 (squareOffset site + 17) ∧
      (squared base site s).regs.get .r12 = s.regs.get .r12 ∧
      ProductOperands c (squareSite site) (execute (squareArgs site) s) (squareDest site) (squareSource site) (squareSource site) ∧
      (execute (squareArgs site) s).rip = callAddress base (squareSite site) ∧
      Crypto.BlsFpMul.X86_64.StandardCall.Inputs (entryState false base (squareSite site) (execute (squareArgs site) s)) (calleeBase false base) := by
  let t := execute (squareArgs site) s
  obtain ⟨checked, offset, resume⟩ := square_addresses false site
  have setup := prepare_square s site current.frame.active
  have kept := current.frame.move (setup.live.trans current.frame.active) setup.memory setup.stack
    (setup.saved .rbx (by decide) (by decide) (by decide))
    (setup.saved .rbp (by decide) (by decide) (by decide))
  have entry := current.move kept setup.memory
  have src : t.regs.get .rdi = (slot c.cpu (squareSource site)).base := by
    rw [setup.left, current.frame.stack, slot_address]
  have dst : t.regs.get .rdx = (slot c.cpu (squareDest site)).base := by
    rw [setup.output, current.frame.stack, slot_address]
  have rhs : t.regs.get .rsi = (slot c.cpu (squareSource site)).base := by
    rw [setup.right, current.frame.stack, slot_address]
  have room : (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs t.mem (slot c.cpu (squareSource site)).base).value < Crypto.BlsFpNeg.modulus := by
    change (slotWords c.cpu t (squareSource site)).value < _
    rw [entry.value]
    exact (Fp.powNat (fpInput c) power).lt
  have args := product_operands c (squareSite site) (squareDest site) (squareSource site) (squareSource site)
    kept.active kept.stack dst src rhs kept.external room
  have atCall : t.rip = callAddress base (squareSite site) := by
    rw [setup.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rfl
  have before := replay_fragment_events checked pc code c.wrapperRights
    (square_grants c.authority s site) kept.active
  have different : squareDest site ≠ squareSource site := by fin_cases site <;> decide
  have small : (squareDest site).val ≤ 1 := by fin_cases site <;> decide
  obtain ⟨_, multiplication, result, inputs⟩ := execute_product_exact c (squareSite site)
    (squareDest site) (squareSource site) (squareSource site) different different args atCall
    (before.keeps_code c.wrapperRights code) (before.keeps_code c.productRights child)
  have done := Crypto.BlsFpPow.X86_64.Standard.StandardCall.ActiveAccumulator.product entry small args result entry.value
  refine ⟨(Native.ofWrapper before).append multiplication, ?_, ?_,
    done.2.trans (setup.saved .r12 (by decide) (by decide) (by decide)), args, atCall, inputs⟩
  · simpa [Nat.mul_two] using done.1
  · rw [squared, result.returnPC, returnAddress, callAddress, BitVec.add_assoc, ← BitVec.ofNat_add, resume]

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
