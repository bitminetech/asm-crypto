import Proofs.BlsFp2Sqrt.RISCVCallState
import Proofs.BlsFpSqrt.RISCVPowerView

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_power)
open EthLib.Cryptography.Bls (Fp)

noncomputable def powerView (base : Addr) (entry : CPU) :=
  view (BlsFpPow.RISCV64.Standard.scope (powerAt base) entry) entry

structure PowerResult (entry out : CPU) (exponent : Nat) : Prop where
  value : (readLimbs out.mem (BlsFpPow.RISCV64.Standard.outputArea entry).base).value =
    fromFp (Fp.powNat (toFp (readLimbs entry.mem (BlsFpPow.RISCV64.Standard.inputArea entry).base).value) exponent)
  returns : out.pc = entry.reg 1#5
  stack : out.reg 2#5 = entry.reg 2#5
  saved : ∀ i : Fin 13,
    out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      entry.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  global : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = entry.reg r
  permission : ∀ p, out.mem.perm p = entry.mem.perm p
  frame : ∀ p, ¬(BlsFpPow.RISCV64.Standard.fullStack entry).Contains p →
    ¬(BlsFpPow.RISCV64.Standard.outputArea entry).Contains p → out.mem.cells p = entry.mem.cells p

theorem realize_power {base : Addr} {entry child : CPU} {events : List (List Access)}
    (call : BlsFpPow.RISCV64.Standard.Invocation (powerAt base)) (narrow : call.cpu = powerView base entry)
    (walk : BlsFpPow.RISCV64.Standard.Native (powerAt base) call.cpu events child)
    (result : BlsFpPow.RISCV64.Standard.SerialResult call child) :
    ∃ out, BlsFpPow.RISCV64.Standard.Native (powerAt base) entry events out ∧
      PowerResult entry out (BlsFpPow.RISCV64.Standard.Invocation.exponentWords call).value := by
  obtain ⟨out, native, relation, frame⟩ := restore_power walk entry narrow
  change child = view (BlsFpPow.RISCV64.Standard.scope (powerAt base) entry) out at relation
  have value := result.output
  unfold BlsFpPow.RISCV64.Standard.tableValue BlsFpPow.RISCV64.Standard.inputFp at value
  have input : (BlsFpPow.RISCV64.Standard.inputArea call.cpu).base = (BlsFpPow.RISCV64.Standard.inputArea entry).base := by
    rw [narrow]
    rfl
  have output : (BlsFpPow.RISCV64.Standard.outputArea call.cpu).base = (BlsFpPow.RISCV64.Standard.outputArea entry).base := by
    rw [narrow]
    rfl
  have baseValue : readLimbs call.cpu.mem (BlsFpPow.RISCV64.Standard.inputArea entry).base =
      readLimbs entry.mem (BlsFpPow.RISCV64.Standard.inputArea entry).base := by
    rw [narrow, powerView, view_mem, BlsFpInverse.RISCV64.Standard.keeps_values]
  rw [relation, view_mem, BlsFpInverse.RISCV64.Standard.keeps_values, input, output, baseValue] at value
  have link := result.pc
  rw [relation, narrow, powerView, view_pc, view_register] at link
  have stack := result.stack
  rw [relation, narrow, powerView, view_register, view_register] at stack
  refine ⟨out, native, ⟨value, link, stack, ?_, ?_, native.perm, ?_⟩⟩
  · intro i
    have saved := result.saved i
    rw [relation, narrow, powerView, view_register, view_register] at saved
    exact saved
  · intro r protects
    have global := result.platform r protects
    rw [relation, narrow, powerView, view_register, view_register] at global
    exact global
  · intro p stack output
    exact frame p (fun either => either.elim output stack)

theorem powers_pair {base : Addr} {s t : CPU}
    (c d : BlsFpPow.RISCV64.Standard.Invocation (powerAt base))
    (left : c.cpu = powerView base s) (right : d.cpu = powerView base t)
    (same : BlsFpPow.RISCV64.Standard.SamePublic c d) :
    ∃ outS outT events, events.length ≤ BlsFpPow.RISCV64.Standard.instructionBound ∧
      BlsFpPow.RISCV64.Standard.Native (powerAt base) s events outS ∧
      BlsFpPow.RISCV64.Standard.Native (powerAt base) t events outT ∧
      PowerResult s outS c.exponentWords.value ∧ PowerResult t outT d.exponentWords.value := by
  obtain ⟨x, y, events, bound, rx, ry, vx, vy⟩ := BlsFpPow.RISCV64.Standard.paired same
  obtain ⟨outS, sx, ax⟩ := realize_power c left rx vx
  obtain ⟨outT, sy, ay⟩ := realize_power d right ry vy
  exact ⟨outS, outT, events, bound, sx, sy, ax, ay⟩

end Crypto.BlsFp2Sqrt.RISCV64
