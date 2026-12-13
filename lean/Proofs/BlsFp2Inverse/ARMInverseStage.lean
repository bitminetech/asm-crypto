import Proofs.BlsFp2Inverse.ARMInverseCall
import Proofs.BlsFp2Inverse.ARMArguments
import Proofs.BlsFpToBytes.ARMEntry

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported

theorem inverse_input_value {origin current : State} (held : Pointers origin current) :
    Crypto.BlsFpInverse.ARM64.Standard.inputValue (entered .invertNorm current) =
      fieldValue current.mem (layout origin).output := by
  have args := invertNorm_args held
  have mem := (arguments_effect .invertNorm current).memory
  unfold Crypto.BlsFpInverse.ARM64.Standard.inputValue Crypto.BlsFpInverse.ARM64.Standard.inputArea fieldValue
  simp only [mem, args.1]

theorem inverse_entry {base : Address} (c : Invocation base) {current : State}
    (held : Pointers c.cpu current) (pc : current.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    (live : current.status = .Running) (canonical : fieldValue current.mem (layout c.cpu).output < modulus) :
    InverseEntry c (entered .invertNorm current) := by
  have called := callee_pc .invertNorm pc
  have ptr := entered_pointers held .invertNorm
  have args := invertNorm_args held
  refine ⟨(arguments_effect _ _).live.trans live, called.1, ptr.stack, ?_, ?_, args.1, args.2,
    (inverse_input_value held).symm ▸ canonical⟩
  · rw [State.spAligned, ptr.stack]
    change ((c.cpu.sp - 128#64) &&& 15#64 == 0#64) = true
    rw [Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 128#64 (eq_of_beq c.alignedSP) (by decide)]
    decide
  · rw [called.2, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
    decide

theorem enter_context {base : Address} {c : Invocation base} {current : State} (ctx : CallContext c current)
    (site : Site) : CallContext c (entered site current) := by
  have memory := (arguments_effect site current).memory
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [memory]; exact ctx.loaded i
  · intro p grant; rw [memory]; exact ctx.read p grant
  · intro p grant; rw [memory]; exact ctx.write p grant
  · intro p grant; rw [memory]; exact ctx.const p grant

theorem inverse_stage {base : Address} (c : Invocation base) {current : State}
    (held : Pointers c.cpu current) (ctx : CallContext c current)
    (pc : current.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    (live : current.status = .Running) (canonical : fieldValue current.mem (layout c.cpu).output < modulus) :
    ∃ out trace, LinkedExecution (imageAt base) current trace out ∧
      InverseResult (entered .invertNorm current) out := by
  have ready := inverse_ready c (inverse_entry c held pc live canonical) (enter_context ctx .invertNorm)
  obtain ⟨_, _, _, _, walk, _, result, _⟩ := Crypto.BlsFpInverse.ARM64.Standard.paired
    (c := inverseInvocation ready) (d := inverseInvocation ready) ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨out, back, returned⟩ := inverse_realize ready walk result
  obtain ⟨_, front⟩ := prefix_run .invertNorm pc (ctx.loaded .wrapper) live
  exact ⟨out, _, front.append back, returned⟩

end Crypto.BlsFp2Inverse.ARM64
