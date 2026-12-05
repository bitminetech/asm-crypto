import Proofs.BlsFp2Mul.X86WrapperFrame
import Proofs.BlsFp2Mul.X86Copy

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord Copied)

def afterCopy (curr : Cpu) := execute outputCopy curr
def atCopy (curr : Cpu) := execute setupCopy curr

structure CopyReady (start curr : Cpu) : Prop where
  source : src curr = (layout start).work + 96#64
  target : dst curr = (layout start).destination + 48#64
  live : curr.ms = none

theorem copy_ready {start curr : Cpu} (p : Pointers start curr) (live : curr.ms = none) :
    CopyReady start (atCopy curr) := by
  obtain ⟨srcEq, dstEq, _, _, _, running⟩ := copy_layout curr live
  exact ⟨srcEq.trans (congrArg (· + 96#64) p.work), dstEq.trans (congrArg (· + 48#64) p.output), running⟩

theorem copy_windows {base : Val} (c : Invocation base) {q : Cpu} (ready : CopyReady c.cpu q) :
    (copiedRegion (dst q) 6).Valid ∧ (copiedRegion (src q) 6).Valid ∧
      (copiedRegion (dst q) 6).Disjoint (copiedRegion (src q) 6) := by
  rw [ready.target, ready.source]
  have v := layout_valid c
  have low : (fieldRegion ((layout c.cpu).work + 96#64)).Valid := slot_valid v 2
  have hi : (fieldRegion ((layout c.cpu).destination + 48#64)).Valid := coeff_valid _ v.output 1
  refine ⟨hi, low, ?_⟩
  intro p ⟨a, b⟩
  exact c.stackOutput p ⟨wrapper_in_stack c p (slot_inside v 2 p b), coeff_inside _ v.output 1 p a⟩

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    DataGrants a copyWord s := by
  simp only [copyWord, DataGrants]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within

set_option maxRecDepth 15000 in
theorem copying_grants {base : Val} (c : Invocation base) {q : Cpu} (ready : CopyReady c.cpu q)
    (n : Nat) (fits : n ≤ 6) :
    DataGrants c.authority (List.replicate n copyWord).flatten q := by
  obtain ⟨out, input, separ⟩ := copy_windows c ready
  induction n with
  | zero => trivial
  | succ n ih =>
    have effect := copy_six q ready.live out input (Or.inr separ) n (by omega)
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      data_grants_append]
    refine ⟨ih (by omega), word_grants _ c.authority effect.live ?_ ?_⟩
    · intro i within
      rw [effect.source, ready.source, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hit : (fieldRegion (slotAddress (layout c.cpu) 2)).Contains
          ((layout c.cpu).work + 96#64 + BitVec.ofNat 64 (8 * n + i)) :=
        caller_region_contains_offset _ (slot_valid (layout_valid c) 2) _ (by change _ < 48; omega)
      exact c.readStack _ (wrapper_in_stack c _ (slot_inside (layout_valid c) 2 _ hit))
    · intro i within
      rw [effect.target, ready.target, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hit : (fieldRegion (coefficientAddress (layout c.cpu).destination 1)).Contains
          ((layout c.cpu).destination + 48#64 + BitVec.ofNat 64 (8 * n + i)) :=
        caller_region_contains_offset _ (coeff_valid _ c.outputValid 1) _ (by change _ < 48; omega)
      exact c.writeOutput _ (coeff_inside _ c.outputValid 1 _ hit)

structure CopyResult (start curr next : Cpu) : Prop where
  pc : next.rip = start.rip + 274#64
  live : next.ms = none
  stack : next.regs.get .rsp = (layout start).work
  memory : byteView next.mem = copyWords (byteView curr.mem) ((layout start).destination + 48#64)
    ((layout start).work + 96#64) 6

set_option maxRecDepth 16000 in
theorem copy_result {base : Val} (c : Invocation base) {curr : Cpu}
    (pointers : Pointers c.cpu curr) (pc : curr.rip = c.cpu.rip + 181#64) (live : curr.ms = none)
    (placed : Placed c.cpu curr c.authority) :
    Path c.cpu c.authority curr (observations outputCopy curr) (afterCopy curr) ∧ CopyResult c.cpu curr (afterCopy curr) := by
  have copy := copy_ready pointers live
  obtain ⟨okD, okS, apart⟩ := copy_windows c copy
  have tail := copy_six (atCopy curr) copy.live okD okS (Or.inr apart) 6 (by decide)
  have serial : afterCopy curr = execute (List.replicate 6 copyWord).flatten (atCopy curr) := by
    rw [afterCopy, exact_copy, execute_append]
    rfl
  obtain ⟨_, _, went, sp, mem, _⟩ := copy_layout curr live
  have summary : CopyResult c.cpu curr (afterCopy curr) := by
    rw [serial]
    refine ⟨?_, tail.live, tail.stack.trans (sp.trans pointers.work), ?_⟩
    · rw [tail.pc, show (atCopy curr).rip = _ from went, pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · rw [tail.memory, copy.source, copy.target, show (atCopy curr).mem = _ from mem]
  have allowed : DataGrants c.authority outputCopy curr := by
    rw [exact_copy, data_grants_append]
    exact ⟨⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, copying_grants c copy 6 (by decide)⟩
  obtain ⟨events, replay, run⟩ := wrapper_fragment placed wrapper_fragments.2.1.1 pc allowed
    wrapper_fragments.2.1.2 rfl summary.live
  rw [wrapper_observation replay wrapper_fragments.2.1.2] at run
  exact ⟨run, summary⟩

end Crypto.BlsFp2Mul.X86_64
