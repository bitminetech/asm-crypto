import Proofs.Ed25519Verify.RISCV64LocalRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Poly1305.RISCV64 (execute execute_append Op)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restricted_scope restricted_read64)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_register)
open private executeView from Proofs.Ed25519Sign.RISCV64Trajectory

private theorem checked_word (i : Fin 4) (s : CPU) :
    let front := firstCompare i
    wordCheck i s = execute
      (if (signatureWord s i).toNat < (orderWord s i).toNat then front else front ++ [greaterEdge i]) s := by
  dsimp only
  unfold wordCheck
  split <;> rename_i h
  · rw [firstCompare, execute_append]
    rfl
  · rw [firstCompare, List.append_assoc, execute_append]
    rfl

theorem executeScan (positions : List (Fin 4)) (s : CPU) :
    execute (scanCode positions s) s = scanWords positions s := by
  induction positions generalizing s with
  | nil => rfl
  | cons i rest ih =>
    by_cases less : (signatureWord s i).toNat < (orderWord s i).toNat
    · have distinct : signatureWord s i ≠ orderWord s i := by intro h; rw [h] at less; omega
      simp only [scanCode, scanWords, if_pos less, if_neg distinct]
      simpa only [if_pos less] using (checked_word i s).symm
    · by_cases eq : signatureWord s i = orderWord s i
      · simp only [scanCode, scanWords, if_neg less, if_pos eq]
        have checked : wordCheck i s = execute (firstCompare i ++ [greaterEdge i]) s := by
          simpa only [if_neg less] using checked_word i s
        rw [execute_append (firstCompare i ++ [greaterEdge i]), ← checked, ih]
      · simp only [scanCode, scanWords, if_neg less, if_neg eq]
        simpa only [if_neg less] using (checked_word i s).symm

theorem executeScalar (s : CPU) : execute (scalarCode s) s = scalarGate s := by
  unfold scalarCode scalarGate
  rw [execute_append]
  exact executeScan _ _

private theorem viewSignature (scope : BorrowScope) (s : CPU) (i : Fin 4) :
    signatureWord (view scope s) i = signatureWord s i := by
  unfold signatureWord
  rw [view_register, view_mem, restricted_read64]

private theorem viewOrder (scope : BorrowScope) (s : CPU) (i : Fin 4) :
    orderWord (view scope s) i = orderWord s i := by
  unfold orderWord
  rw [view_register, view_mem, restricted_read64]

private theorem viewWordCheck (scope : BorrowScope) (i : Fin 4) (s : CPU) :
    wordCheck i (view scope s) = view scope (wordCheck i s) := by
  rw [checked_word i (view scope s), checked_word i s, viewSignature, viewOrder, executeView]

private theorem scanCode_view (scope : BorrowScope) (positions : List (Fin 4)) (s : CPU) :
    scanCode positions (view scope s) = scanCode positions s := by
  induction positions generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [scanCode, viewSignature, viewOrder, viewWordCheck, ih]

theorem scalarCode_view (scope : BorrowScope) (s : CPU) : scalarCode (view scope s) = scalarCode s := by
  simp only [scalarCode, orderSetupState, executeView, scanCode_view]

private theorem scanKeeps (ps : List (Fin 4)) (s : CPU) (r : Reg)
    (fixed : r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 28#5) :
    (scanWords ps s).reg r = s.reg r := by
  rw [← executeScan]
  apply Crypto.Poly1305.RISCV64.execute_keeps_register
  induction ps generalizing s with
  | nil => simp only [scanCode]; rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  | cons i rest ih =>
    have front : (firstCompare i).all (fun k => !(k.target == some r)) = true := by
      rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide +kernel
    have back : (!( (greaterEdge i).target == some r)) = true := by
      rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> decide +kernel
    simp only [scanCode]
    split
    · exact front
    · split <;> simp only [List.all_append, front, List.all_cons, back, List.all_nil, Bool.and_true, Bool.true_and, ih]

private theorem gateKeeps (s : CPU) (r : Reg)
    (fixed : r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
    (scalarGate s).reg r = s.reg r := by
  apply (scanKeeps _ _ r (by tauto)).trans
  unfold orderSetupState
  apply Crypto.Poly1305.RISCV64.execute_keeps_register
  rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem scalar_run {scope : BorrowScope} {base : Addr} {root s : CPU}
    (text : CallerText image base extent s) (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + 78#64) (even : base.toNat % 2 = 0) (loc : Locals root s)
    (grants : ∀ i (a : Access), a ∈ orderTaps i (orderSetupState (view scope s)) →
      a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode (scalarCode s) s) next out ∧
      Locals root out ∧ KeepsPlatform s out ∧ out.reg 28#5 = base + 0x1728#64 ∧
      out.pc = base + (if orderedValue (signatureWord (orderSetupState s)) <
      orderedValue (orderWord (orderSetupState s)) then 152#64 else 416#64) ∧
      (∀ p, scope.protected p → out.mem.read8 p = s.mem.read8 p) ∧ (observePolyCode (scalarCode s) s).length ≤ 19 := by
  obtain ⟨ev, trace, cost, observed⟩ := scalarGate_replay (clipText text held) pc even
    (restricted_scope scope s.mem) grants
  rw [observed, scalarCode_view, ← executeScalar, scalarCode_view] at trace
  obtain ⟨next, out, ran, agree, sys, own, nextPC, regs, bytes⟩ :=
    replayResolved trace env tick m board state
  rw [executeScalar] at nextPC regs bytes
  have reg (r : Reg) : out.reg r = (scalarGate s).reg r := by simp only [CPU.reg, regs]
  have keep (r : Reg) (h : r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 19#5) :
      out.reg r = s.reg r := (reg r).trans (gateKeeps s r h)
  have g := scalarGate_effect base s pc
  have table := (orderSetup_effect s).2.1
  refine ⟨next, out, ⟨ran, agree, sys, own⟩, ⟨(keep 2 (by decide)).trans loc.1, (keep 8 (by decide)).trans loc.2.1,
    (keep 9 (by decide)).trans loc.2.2.1, (keep 18 (by decide)).trans loc.2.2.2.1,
    (keep 19 (by decide)).trans loc.2.2.2.2⟩, ?_, ?_, nextPC.trans g.1, ?_, ?_⟩
  · intro r h
    rcases h with rfl | rfl <;> exact keep _ (by decide)
  · rw [reg, scalarGate, scanKeeps _ _ _ (by decide)]
    change (orderSetupState s).reg 28 = _
    rw [table, pc, BitVec.add_assoc]
    rfl
  · intro p h
    exact (bytes p h).trans (congrArg (fun mem : Arm64.Memory => mem.read8 p) g.2.1)
  · rw [observed, scalarCode_view] at cost
    simpa only [Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length] using cost

end Crypto.Ed25519.Verify.RISCV64
