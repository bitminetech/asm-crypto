import Proofs.BlsFpFromBytes64.RISCVZeroPath

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute execute_append)
open Crypto.AES128CTR.RISCV64 (Op observations)

private theorem even_sum (p delta : Addr) (pAligned : p.toNat % 2 = 0) (dAligned : delta.toNat % 2 = 0) :
    (p + delta).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod _ _ 2, pAligned, dAligned]

private theorem image_even (p : Addr) (aligned : p.toNat % 2 = 0) (i : Image) :
    (i.address p).toNat % 2 = 0 := by
  cases i
  · exact aligned
  · exact even_sum p (BitVec.ofInt 64 riscvMulDelta) aligned (by decide +kernel)
  · exact even_sum p (BitVec.ofInt 64 riscvAddDelta) aligned (by decide +kernel)

theorem original_placed {base : Addr} (c : Invocation base) : Placed c.cpu c.cpu := by
  have loc (i : Image) : i.addr c.cpu = i.address base := congrArg (fun p => i.address p) c.pc
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [loc]
    exact c.loaded i
  · intro i
    rw [loc]
    exact c.executable i
  · intro i
    rw [loc]
    exact image_even base c.baseAligned i

set_option maxRecDepth 16000 in
theorem operands_path {base : Addr} (c : Invocation base) (n : Nat) (fits : n ≤ 8) :
    ∃ events, Path c.cpu c.cpu events (operandsAfter (captured c.cpu) n) := by
  induction n with
  | zero => exact ⟨_, capture_path c (original_placed c)⟩
  | succ n ih =>
    obtain ⟨events, past⟩ := ih (by omega)
    let prev := operandsAfter (captured c.cpu) n
    have src : prev.reg 18 = (input c.cpu).base :=
      (operands_register _ _ (by omega) 18 (by decide) (by decide)).trans (captured_source c.cpu)
    have sp : prev.reg 2#5 = (localArea c.cpu).base := by
      have h := operands_register (captured c.cpu) n (by omega) 2#5 (by decide) (by decide)
      rw [local_area_base]
      exact h.trans (captured_stack c.cpu)
    have pc : prev.pc = c.cpu.pc + BitVec.ofNat 64 (32 + 76 * n) := by
      rw [show prev.pc = _ from operands_pc _ n, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    have next := one_operand_path c past (past.keeps_placed (original_placed c)) ⟨n, by omega⟩ pc src sp
    rw [advance_operands]
    exact ⟨_, past.append next⟩

set_option maxRecDepth 16000 in
theorem clearing_path {base : Addr} (c : Invocation base) (n : Nat) (fits : n ≤ 4) :
    ∃ events, Path c.cpu c.cpu events (zeroAfter (operandsAfter (captured c.cpu) 8) n) := by
  let s := operandsAfter (captured c.cpu) 8
  have pc : s.pc = c.cpu.pc + 640#64 := by
    rw [show s.pc = _ from operands_pc _ 8]
    change c.cpu.pc + 32#64 + 608#64 = _
    rw [BitVec.add_assoc]
    rfl
  have sp : s.reg 2#5 = (localArea c.cpu).base := by
    have h := operands_register (captured c.cpu) 8 (by decide) 2#5 (by decide) (by decide)
    rw [local_area_base]
    exact h.trans (captured_stack c.cpu)
  induction n with
  | zero =>
    obtain ⟨events, past⟩ := operands_path c 8 (by decide)
    exact ⟨_, past.append (zero_head_path (past.keeps_placed (original_placed c)) pc)⟩
  | succ n ih =>
    obtain ⟨events, past⟩ := ih (by omega)
    have next := zero_iteration_path c ⟨n, by omega⟩ sp pc past (past.keeps_placed (original_placed c))
    exact ⟨_, past.append next⟩

theorem initialized_path {base : Addr} (c : Invocation base) :
    ∃ events, Path c.cpu c.cpu events (initialized c.cpu) := by
  rw [initialized, show execute loadInput (captured c.cpu) = _ from load_operands _ 8 (by decide)]
  have exact_state (s : CPU) : execute zeroPath s = zeroAfter s 4 := by
    simp only [zeroPath, execute_append, zero_setup_effect, zero_body_effect, zeroAfter]
  rw [exact_state]
  exact clearing_path c 4 (by decide)

end Crypto.BlsFpFromBytes64.RISCV64
