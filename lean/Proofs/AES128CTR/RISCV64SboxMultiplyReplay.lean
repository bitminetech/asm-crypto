import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64Sbox
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private def coefficientLoad : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar (.load .double 11 11 0) 2)

private def multiplyTail : List Op := multiplyBody.drop 11 ++ [multiplyBranch]

private theorem multiply_code_split :
    multiplyBody ++ [multiplyBranch] = multiplyBody.take 10 ++ coefficientLoad :: multiplyTail := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem multiply_data (s : CPU)
    (read : (Access.read (coefficientAddress s) .double).permitted s.mem = true) :
    DataGrants (multiplyBody ++ [multiplyBranch]) s := by
  rw [multiply_code_split, data_grants_append]
  let prepared := runDecoded (multiplyBody.take 10) s
  refine ⟨DataGrants.no_memory _ _ (by decide +kernel), ?_⟩
  refine ⟨?_, DataGrants.no_memory _ _ (by decide +kernel)⟩
  change ([Access.read (prepared.reg 11#5 + 0#64) .double]).all (Access.permitted prepared.mem) = true
  simp only [List.all_cons, List.all_nil, Bool.and_true, BitVec.add_zero, show prepared.reg 11#5 = _ from multiply_coefficient_pointer s,
    show prepared.mem = _ from multiply_coefficient_memory s]
  exact read

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem multiply_fragments_checked (site : Fin 4) :
    checkFragment .sbox (multiplyOffsets.get site) (multiplyBody ++ [multiplyBranch]) = true := by
  fin_cases site <;> decide +kernel

private theorem multiply_decoded (s : CPU) : runDecoded (multiplyBody ++ [multiplyBranch]) s = runMultiplyStep s := by
  simp only [runDecoded, runMultiplyStep, runMultiplyBody, List.foldl_append, List.foldl_cons, List.foldl_nil]

def multiplicationEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => observations (multiplyBody ++ [multiplyBranch]) s ++ multiplicationEvents (runMultiplyStep s) n

private theorem run_multiplication_zero (s : CPU) : runMultiplication s 0 = s := rfl

attribute [local irreducible] runMultiplyStep

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem sbox_multiplication_observed (base : BitVec 64) (site : Fin 4) (s : CPU) (n : Nat) (bound : n ≤ 8)
    (index : 0 < n → s.reg 13#5 = BitVec.ofNat 64 (8 * (n - 1)))
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplyOffsets.get site))
    (permissions : ∀ i < n,
      (Access.read (s.reg 14#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (multiplicationEvents s n) (runMultiplication s n) ∧ (multiplicationEvents s n).length = 29 * n := by
  induction n generalizing s with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let next := runMultiplyStep s
    have current : s.reg 13#5 = BitVec.ofNat 64 (8 * n) := index (by omega)
    have read : (Access.read (coefficientAddress s) .double).permitted s.mem = true := by
      rw [coefficientAddress, current]
      exact permissions n (by omega)
    have ran := fragment_observed (multiply_fragments_checked site) pc loaded entry (multiply_data s read)
    rw [multiply_decoded] at ran
    have first : (observations (multiplyBody ++ [multiplyBranch]) s).length = 29 := by rw [observations_length]; rfl
    rw [run_multiplication_succ]
    by_cases done : n = 0
    · subst n
      rw [run_multiplication_zero]
      simpa only [multiplicationEvents, List.append_nil] using And.intro ran first
    · obtain ⟨_, _, mem, count, coeff, _, _, branch⟩ := multiply_step_effect s i current
      have again : next.pc = s.pc := by
        rw [show next.pc = _ from branch, if_neg (show i ≠ 0 by intro h; exact done (congrArg Fin.val h))]
      have remaining : next.reg 13#5 = BitVec.ofNat 64 (8 * (n - 1)) := by
        rw [show next.reg 13#5 = _ from count, current,
          show 8 * n = 8 * (n - 1) + 8 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have readRest (j : Nat) (inside : j < n) :
          (Access.read (next.reg 14#5 + BitVec.ofNat 64 (8 * j)) .double).permitted next.mem = true := by
        rw [show next.reg 14#5 = _ from coeff, show next.mem = _ from mem]
        exact permissions j (by omega)
      obtain ⟨rest, count⟩ := ih next (by omega) (fun _ => remaining) (again.trans pc)
        readRest (ran.keeps_code loaded) (ran.keeps_exec entry)
      exact ⟨ran.append rest, by rw [multiplicationEvents, List.length_append, first, count, Nat.mul_succ, Nat.add_comm]⟩

theorem sbox_multiplication_native (base : BitVec 64) (site : Fin 4) (s : CPU) (n : Nat) (bound : n ≤ 8)
    (index : 0 < n → s.reg 13#5 = BitVec.ofNat 64 (8 * (n - 1)))
    (pc : s.pc = CtrRoutine.sbox.address base + BitVec.ofNat 64 (multiplyOffsets.get site))
    (permissions : ∀ i < n,
      (Access.read (s.reg 14#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (loaded : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (runMultiplication s n) ∧ events.length = 29 * n :=
  ⟨_, sbox_multiplication_observed base site s n bound index pc permissions loaded entry⟩

private def multiplyPublicRegisters : List Crypto.RISCV64.Reg := [0#5, 1#5, 2#5, 10#5, 13#5, 14#5]

theorem multiplication_public_trace {s t : CPU} (n : Nat) (same : PublicFlow multiplyPublicRegisters s t) :
    multiplicationEvents s n = multiplicationEvents t n ∧
    PublicFlow multiplyPublicRegisters (runMultiplication s n) (runMultiplication t n) := by
  induction n generalizing s t with
  | zero => exact ⟨rfl, same⟩
  | succ n ih =>
    have flow := public_fragment (ops := multiplyBody ++ [multiplyBranch]) (selected := multiplyPublicRegisters)
      (by decide +kernel) same
    have next := flow.2
    rw [multiply_decoded, multiply_decoded] at next
    have tail := ih next
    simp only [multiplicationEvents, run_multiplication_succ]
    exact ⟨congrArg₂ List.append flow.1 tail.1, tail.2⟩

end Crypto.AES128CTR.RISCV64
