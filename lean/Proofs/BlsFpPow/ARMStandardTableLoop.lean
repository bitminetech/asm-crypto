import Proofs.BlsFpPow.ARMStandardTableProduct
import Proofs.BlsFpPow.ARMLatch

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (TablePosition tableUpdate move_table)
open Crypto.Kzg.FrInverse.ARM64 (sibling_disjoint)
open EthLib.Cryptography.Bls (Fp)

structure TableAt {base : Word} (c : Invocation base) (s : State) (a : Fp) (count : Nat) : Prop where
  work : WorkingMemory c s
  live : s.status = .Running
  index : TablePosition s count
  pc : s.pc = base + (if count < 16 then 116#64 else 148#64)
  destination : s.readReg64 .x19 = (outputArea c.cpu).base
  address : s.readReg64 .x20 = (exponentArea c.cpu).base
  entries : ∀ i : Fin 16, i.val < count →
    (readWords s.mem (slot c.cpu (tableSlot i)).base).value = powerValue a i.val

private def keepTable (r : Nat) : Bool := decide (r = 19 ∨ r = 20 ∨ r = 21)
private theorem latch_frame (s : State) : RegisterFrame keepTable s (runDecoded tableUpdate s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem table_step {base : Word} (c : Invocation base) {s : State} (a : Fp) (i : Fin 16)
    (starts : 2 ≤ i.val) (current : TableAt c s a i.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ TableAt c out a (i.val + 1) := by
  let previous : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  have old : previous.val < i.val := by change i.val - 1 < i.val; omega
  have first : (1 : Fin 16).val < i.val := by change 1 < i.val; omega
  obtain ⟨mid, early, path, value, other, ret, stack, active, working, wcode, pcode,
    r19, r20, r21, r22, r23⟩ := table_product c i starts current.work current.live
      (by simpa only [if_pos i.isLt] using current.pc) current.index.cursor wrapper product a
      (current.entries previous old) (current.entries 1 first)
  have position : TablePosition mid i.val := by
    refine ⟨r22.trans current.index.index, ?_⟩
    rw [stack]
    exact r23.trans current.index.cursor
  let out := runDecoded tableUpdate mid
  have after := move_table mid i position
  have outLive : out.status = .Running := after.status.trans active
  have midPC : mid.pc = base + 132#64 := by
    rw [ret, current.pc, if_pos i.isLt]
    bv_omega
  have bytes : Checked 132 tableUpdate := by decide +kernel
  obtain ⟨_, _, latch⟩ := wrapper_fragment bytes midPC wcode outLive
  have whole := path.append latch
  have regs := latch_frame mid
  refine ⟨out, _, whole, ⟨?_, outLive, after.position, ?_, (regs.regs 19#5 (by decide)).trans (r19.trans current.destination), (regs.regs 20#5 (by decide)).trans (r20.trans current.address), ?_⟩⟩
  · refine ⟨after.stack.trans working.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside
      rw [after.memory]
      exact working.sameOutsideStack p outside
    · intro addr size readable
      exact linked_keeps_read whole addr size (current.work.readable addr size readable)
    · intro addr size
      exact (linked_keeps_write whole addr size).trans (current.work.writable addr size)
    · intro p saved; rw [after.memory]; exact working.saved p saved
  · rw [after.pc, midPC]
    by_cases again : i.val + 1 < 16 <;> simp only [again, if_true, if_false] <;> bv_omega
  · intro j set
    rw [after.memory]
    by_cases same : j = i
    · subst j
      exact value
    · have earlier : j.val < i.val := by
        have unequal : j.val ≠ i.val := fun h => same (Fin.ext h)
        omega
      have apart : (slot c.cpu (tableSlot i)).Disjoint (slot c.cpu (tableSlot j)) :=
        sibling_disjoint (slot_separated c (by change j.val + 1 < i.val + 1; omega))
      rw [other _ apart]
      exact current.entries j earlier

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem fill_table {base : Word} (c : Invocation base) (s : State) (a : Fp) (left : Nat) (fits : left ≤ 14)
    (known : TableAt c s a (16 - left))
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ TableAt c out a 16 := by
  induction left generalizing s with
  | zero => exact ⟨s, [], .nil _ known.live, known⟩
  | succ left ih =>
    let i : Fin 16 := ⟨16 - (left + 1), by omega⟩
    obtain ⟨mid, early, first, next⟩ := table_step c a i (by change 2 ≤ 16 - (left + 1); omega)
      known wrapper product
    have count : i.val + 1 = 16 - left := by change 16 - (left + 1) + 1 = _; omega
    rw [count] at next
    obtain ⟨out, later, rest, done⟩ := ih mid (by omega) next (first.keeps_code wrapper) (first.keeps_code product)
    exact ⟨out, early ++ later, first.append rest, done⟩

end Crypto.BlsFpPow.ARM64.Standard
