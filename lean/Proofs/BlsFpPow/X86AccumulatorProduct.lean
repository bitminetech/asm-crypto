import Proofs.BlsFpPow.X86Accumulator

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp)

theorem table_value_product {base : Val} (c : Invocation base) (lhs rhs : Nat) :
    referenceValue (tableValue c lhs) (tableValue c rhs) = tableValue c (lhs + rhs) := by
  change referenceValue (fromFp (Fp.powNat (fpInput c) lhs)) (fromFp (Fp.powNat (fpInput c) rhs)) =
    fromFp (Fp.powNat (fpInput c) (lhs + rhs))
  rw [← encoded_product]
  congr 1
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  change EthLib.Cryptography.Montgomery.toZMod ((fpInput c ^ lhs) * (fpInput c ^ rhs)) =
    EthLib.Cryptography.Montgomery.toZMod (fpInput c ^ (lhs + rhs))
  simp [EthLib.Cryptography.Montgomery.toZMod_mul, EthLib.Cryptography.Montgomery.toZMod_pow, pow_add]

theorem TableFrame.move {base : Val} {c : Invocation base} {s t : Cpu}
    (frame : TableFrame c s) (live : t.ms = none) (mem : t.mem = s.mem)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (dst : t.regs.get .rbx = s.regs.get .rbx)
    (exp : t.regs.get .rbp = s.regs.get .rbp) : TableFrame c t :=
  ⟨sp.trans frame.stack, live, dst.trans frame.output, exp.trans frame.exponent,
    mem.symm ▸ frame.external, mem.symm ▸ frame.saved⟩

theorem Accumulator.move {base : Val} {c : Invocation base} {s t : Cpu} {power : Nat}
    (old : Accumulator c s power) (frame : TableFrame c t) (same : t.mem = s.mem) : Accumulator c t power := by
  refine ⟨frame, ?_, ?_⟩
  · change (Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu 0).base).value = _
    rw [same]
    exact old.value
  · intro i
    change (Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu (digitSlot i)).base).value = _
    rw [same]
    exact old.entries i

theorem Accumulator.product {base : Val} {c : Invocation base} {site : Site} {s t : Cpu}
    {power rightPower : Nat} {rhs : Slot} {answer : Words}
    (old : Accumulator c s power) (args : ProductOperands c site s 0 0 rhs)
    (result : ProductResult base site s t answer)
    (right : (slotWords c.cpu s rhs).value = tableValue c rightPower) :
    Accumulator c t (power + rightPower) ∧ t.regs.get .r12 = s.regs.get .r12 := by
  have registers := result.keeps_registers
  refine ⟨⟨⟨result.stack.trans old.frame.stack, result.result.live,
    registers.1.trans old.frame.output, registers.2.1.trans old.frame.exponent,
    result.keeps_outside_frame args old.frame.external, ?_⟩, ?_, ?_⟩, registers.2.2.1⟩
  · have same := result.preserves_region args (child_saved_separate c) (slot_saved_separate c 0)
    intro p inside
    exact (same p inside).trans (old.frame.saved p inside)
  · have written : slotWords c.cpu t 0 = answer := by
      change Crypto.BlsFpMul.X86_64.readLimbs t.mem (slot c.cpu 0).base = _
      rw [← args.output]
      exact result.written
    rw [written, result.slot_value args]
    rw [show (Crypto.BlsFpMul.X86_64.readLimbs s.mem (slot c.cpu 0).base).value = tableValue c power from old.value,
      show (Crypto.BlsFpMul.X86_64.readLimbs s.mem (slot c.cpu rhs).base).value = tableValue c rightPower from right]
    exact table_value_product _ _ _
  · intro i
    have apart := slot_separate c 0 (digitSlot i) (by change 0 < i.val + 1; omega)
    have bytes := result.preserves_region args (child_stack_slot c (digitSlot i)) apart
    have values := read_words_eq bytes (slot_valid c _) (by change 48 ≤ 48; decide)
    exact (congrArg Words.value values).trans (old.entries i)

abbrev SquareSite := Fin 4
def squareSite (j : SquareSite) : Site := ⟨j.val + 1, by have := j.isLt; omega⟩
def squareOffset (j : SquareSite) : Nat := 426 + 17 * j.val

set_option maxRecDepth 17000 in
private theorem square_addresses (i : SquareSite) :
    checkedFragment (squareOffset i) squareArgs = true ∧
    squareOffset i + 12 = siteOffset (squareSite i) ∧ siteOffset (squareSite i) + 5 = squareOffset i + 17 := by
  fin_cases i <;> decide +kernel

private theorem square_grants (a : Crypto.Baseline.Authority) (s : Cpu) : DataGrants a squareArgs s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def squared (base : Val) (site : SquareSite) (s : Cpu) : Cpu :=
  productOutput base (squareSite site) (execute squareArgs s)

def squareEvents (base : Val) (site : SquareSite) (s : Cpu) : List Event :=
  publicEvents squareArgs s ++ productEvents base (squareSite site) (execute squareArgs s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
theorem accumulator_square_exact {base : Val} (c : Invocation base) {s : Cpu} (site : SquareSite) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + BitVec.ofNat 64 (squareOffset site))
    (code : loaded x86Instructions base s) (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    Native base c.authority s (squareEvents base site s) (squared base site s) ∧
      Accumulator c (squared base site s) (power * 2) ∧
      (squared base site s).rip = base + BitVec.ofNat 64 (squareOffset site + 17) ∧
      (squared base site s).regs.get .r12 = s.regs.get .r12 ∧
      ProductOperands c (squareSite site) (execute squareArgs s) 0 0 0 ∧
      (execute squareArgs s).rip = callAddress base (squareSite site) ∧
      Crypto.BlsFpMul.X86_64.Inputs (entryState base (squareSite site) (execute squareArgs s)) (calleeBase base) := by
  let t := execute squareArgs s
  obtain ⟨checked, offset, resume⟩ := square_addresses site
  have setup := prepare_square s current.frame.active
  have live : t.ms = none := setup.live.trans current.frame.active
  have kept := current.frame.move live setup.memory setup.stack
    (setup.saved .rbx (by decide) (by decide) (by decide)) (setup.saved .rbp (by decide) (by decide) (by decide))
  have entry := current.move kept setup.memory
  have slotZero : s.regs.get .rsp = (slot c.cpu 0).base := by
    rw [current.frame.stack, slot_address, show BitVec.ofNat 64 (48 * (0 : Slot).val) = 0#64 from rfl, BitVec.add_zero]
  have room : (slotWords c.cpu t 0).value < Crypto.BlsFpNeg.modulus := by
    rw [entry.value]
    exact (Fp.powNat (fpInput c) power).lt
  have args := product_operands c (squareSite site) 0 0 0 live kept.stack
    (setup.output.trans slotZero) (setup.left.trans slotZero) (setup.right.trans slotZero) kept.external room
  have atCall : t.rip = callAddress base (squareSite site) := by
    rw [setup.pc, pc, callAddress, BitVec.add_assoc, ← show BitVec.ofNat 64 12 = 12#64 from rfl, ← BitVec.ofNat_add, offset]
  have before := replay_fragment_events checked pc code c.wrapperRights (square_grants c.authority s) live
  obtain ⟨_, multiplication, result, inputs⟩ := execute_product_exact c (squareSite site) 0 0 0 args atCall
    (before.keeps_code c.wrapperRights code) (before.keeps_code c.productRights child)
  have done := entry.product args result entry.value
  refine ⟨(Native.ofWrapper before).append multiplication, ?_, ?_,
    done.2.trans (setup.saved .r12 (by decide) (by decide) (by decide)), args, atCall, inputs⟩
  · simpa only [Nat.mul_two] using done.1
  · rw [squared, result.returnPC, returnAddress, callAddress, BitVec.add_assoc,
      ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add, resume]

theorem accumulator_square {base : Val} (c : Invocation base) {s : Cpu} (site : SquareSite) (power : Nat)
    (current : Accumulator c s power) (pc : s.rip = base + BitVec.ofNat 64 (squareOffset site))
    (code : loaded x86Instructions base s) (child : Crypto.BlsFpMul.X86_64.loaded (calleeBase base) s) :
    ∃ events, Native base c.authority s events (squared base site s) ∧
      Accumulator c (squared base site s) (power * 2) ∧
      (squared base site s).rip = base + BitVec.ofNat 64 (squareOffset site + 17) ∧
      (squared base site s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨run, readout, position, count, _⟩ := accumulator_square_exact c site power current pc code child
  exact ⟨_, run, readout, position, count⟩

end Crypto.BlsFpPow.X86_64
