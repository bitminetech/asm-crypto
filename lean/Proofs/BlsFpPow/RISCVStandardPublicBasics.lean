import Proofs.BlsFpPow.RISCVStandardExponent
import Proofs.BlsFpPow.RISCVStandardCopyTrace

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied examine examine_effect exponentAddress)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  input : a.cpu.reg 10#5 = b.cpu.reg 10#5
  output : a.cpu.reg 12#5 = b.cpu.reg 12#5
  exponent : a.cpu.reg 11#5 = b.cpu.reg 11#5
  value : a.exponentWords.value = b.exponentWords.value
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

theorem SamePublic.local_stack {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    localBase a.cpu = localBase b.cpu := congrArg (· - 928#64) same.stack

theorem SamePublic.slot {base : Addr} {a b : Invocation base} (same : SamePublic a b) (i : Slot) :
    (Standard.slot a.cpu i).base = (Standard.slot b.cpu i).base := by
  rw [slot_address, slot_address, same.local_stack]

theorem observations_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

theorem fetch_linear_public (ops : List Op) {s t : CPU} (same : s.pc = t.pc)
    (each : ∀ op ∈ ops, FetchLinear op) :
    observations ops s = observations ops t ∧ (execute ops s).pc = (execute ops t).pc := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons op tail ih =>
    have here := each op List.mem_cons_self
    have next : (op.step s).pc = (op.step t).pc := by rw [here.pc, here.pc, same]
    have after := ih next (fun v h => each v (List.mem_cons_of_mem _ h))
    refine ⟨?_, after.2⟩
    simp only [observations, here.access, same, after.1]

theorem fetch_last_public (ops : List Op) (last : Op) {s t : CPU} (same : s.pc = t.pc)
    (each : ∀ op ∈ ops, FetchLinear op) (only : FetchOnly last) :
    observations (ops ++ [last]) s = observations (ops ++ [last]) t := by
  have ahead := fetch_linear_public ops same each
  rw [observations_append, observations_append, ahead.1]
  simp only [observations, only.access, ahead.2]

theorem latch_public (site : LatchSite) {s t : CPU} (same : s.pc = t.pc) :
    observations site.code s = observations site.code t := by
  have first : FetchLinear decrement := ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩
  have next : FetchOnly site.jump := by cases site <;> exact ⟨fun _ => rfl, by decide⟩
  exact fetch_last_public [decrement] site.jump same (fun op h => List.mem_singleton.mp h ▸ first) next

theorem repeated_copy_public {s t : CPU} (n : Nat) (pc : s.pc = t.pc)
    (src : source s = source t) (dst : target s = target t) :
    repeatedCopyEvents s.pc (source s) (target s) n = repeatedCopyEvents t.pc (source t) (target t) n := by
  rw [pc, src, dst]

end Crypto.BlsFpPow.RISCV64.Standard
