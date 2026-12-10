import Proofs.ModularAdd.RISCVReplay
import Proofs.Ed25519ScalarAdd.RISCVEffects

namespace Crypto.Ed25519.ScalarAdd.RISCV64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.RISCV64

open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append linear_run_pc run_keeps_register)
open Crypto.RISCV64 (CPU Addr Access Width Reg)

private structure Operand where
  write : Bool
  base : Reg
  offset : Addr
  width : Width

def Operand.eval (a : Operand) (s : CPU) : Access :=
  if a.write then .write (s.reg a.base + a.offset) a.width else .read (s.reg a.base + a.offset) a.width

private def forms (op : Op) : List Operand :=
  match op with
  | .core (.core (.core (.scalar ⟨.load w _ r off, _⟩))) => [⟨false, r, off, w⟩]
  | .core (.core (.core (.scalar ⟨.store w _ r off, _⟩))) => [⟨true, r, off, w⟩]
  | .loadUnsignedWord _ base offset => [⟨false, base, offset, .word⟩]
  | _ => []

private theorem accesses_forms (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (forms op).map (·.eval s) := by
  cases op with
  | core p =>
    cases p with
    | core c =>
      cases c with
      | core h =>
        cases h with
        | scalar native => obtain ⟨kind, width⟩ := native; cases kind <;> rfl
        | jal | sub | lui => rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

private def bases (read write : List Reg) := read ++ write
private def inWindow (extent : Nat) (read write : List Reg) (a : Operand) : Bool :=
  decide (a.offset.toNat + 8 ≤ extent ∧ a.offset.toNat % 8 = 0 ∧ a.width = .double) && (if a.write then write else read).contains a.base

private theorem window_base {a : Operand} {extent : Nat} {read write : List Reg} (c : inWindow extent read write a = true) :
    a.base ∈ bases read write := by
  simp only [inWindow, Bool.and_eq_true, List.contains_iff_mem] at c
  unfold bases
  cases h : a.write <;> simp only [h, Bool.false_eq_true, if_false, if_true] at c
  · exact List.mem_append_left _ c.2
  · exact List.mem_append_right _ c.2

private theorem window_address {a : Operand} {extent : Nat} {read write : List Reg} {s t : CPU}
    (c : inWindow extent read write a = true) (same : ∀ r ∈ bases read write, s.reg r = t.reg r) : a.eval s = a.eval t := by
  simp only [Operand.eval, same _ (window_base c)]

private def keeps (regs : List Reg) (op : Op) : Bool := regs.all (fun r => decide (op.registerTarget ≠ some r))

private theorem keepsAddress {regs : List Reg} {op : Op} (s : CPU) (c : keeps regs op = true)
    (r : Reg) (hr : r ∈ regs) : (op.step s).reg r = s.reg r :=
  op.keeps_register s r (of_decide_eq_true (List.all_eq_true.mp c r hr))

def sizedPhaseChecked (extent : Nat) (read write : List Reg) (ops : List Op) : Bool :=
  ops.all (fun op => (forms op).all (inWindow extent read write) && keeps (bases read write) op)

structure SizedWindows (extent : Nat) (read write : List Reg) (s : CPU) : Prop where
  read : ∀ r ∈ read, ∀ off, off % 8 = 0 → off + 8 ≤ extent → (Access.read (s.reg r + BitVec.ofNat 64 off) .double).permitted s.mem = true
  write : ∀ r ∈ write, ∀ off, off % 8 = 0 → off + 8 ≤ extent → (Access.write (s.reg r + BitVec.ofNat 64 off) .double).permitted s.mem = true

private theorem SizedWindows.grant {extent : Nat} {read write : List Reg} {s : CPU} (w : SizedWindows extent read write s) (a : Operand)
    (tested : inWindow extent read write a = true) : (a.eval s).permitted s.mem = true := by
  simp only [inWindow, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at tested
  obtain ⟨⟨fits, aligned, width⟩, region⟩ := tested
  cases kind : a.write
  · simp only [kind, Bool.false_eq_true, if_false] at region
    simpa only [Operand.eval, kind, Bool.false_eq_true, if_false, BitVec.ofNat_toNat, width] using w.read _ region _ aligned fits
  · simp only [kind, if_true] at region
    simpa only [Operand.eval, kind, if_true, BitVec.ofNat_toNat, width] using w.write _ region _ aligned fits

private theorem SizedWindows.advance {extent : Nat} {read write : List Reg} {s : CPU} (w : SizedWindows extent read write s) (op : Op)
    (frame : ∀ r ∈ bases read write, (op.step s).reg r = s.reg r) : SizedWindows extent read write (op.step s) := by
  constructor
  · intro r member off aligned fits
    rw [frame r (List.mem_append_left _ member)]
    exact op.permitted_after s _ (w.read _ member _ aligned fits)
  · intro r member off aligned fits
    rw [frame r (List.mem_append_right _ member)]
    exact op.permitted_after s _ (w.write _ member _ aligned fits)

theorem sized_phase_grants {s : CPU} {extent : Nat} {read write : List Reg} {ops : List Op} (w : SizedWindows extent read write s)
    (checked : sizedPhaseChecked extent read write ops = true) : DataGrants ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons op next ih =>
    simp only [sizedPhaseChecked, List.all_cons, Bool.and_eq_true] at checked
    refine ⟨?_, ih (w.advance op (keepsAddress s checked.1.2)) checked.2⟩
    have decode := accesses_forms op s
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true
    rw [decode]
    simp only [List.drop_succ_cons, List.drop_zero]
    apply List.all_eq_true.mpr
    intro a member
    obtain ⟨form, available, rfl⟩ := List.mem_map.mp member
    exact w.grant form (List.all_eq_true.mp checked.1.1 form available)

def publicPath (ops : List Op) : Bool :=
  match ops with
  | [] | [_] => true
  | op :: next :: tail => op.linear && publicPath (next :: tail)

theorem sized_phase_public {s t : CPU} {extent : Nat} {read write : List Reg} {ops : List Op}
    (checked : sizedPhaseChecked extent read write ops = true) (straight : publicPath ops = true)
    (pc : s.pc = t.pc) (same : ∀ r ∈ bases read write, s.reg r = t.reg r) :
    observations ops s = observations ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op tail ih =>
    simp only [sizedPhaseChecked, List.all_cons, Bool.and_eq_true] at checked
    have operands : op.accesses s = op.accesses t := by
      rw [accesses_forms op s, accesses_forms op t, pc]
      apply congrArg (_ :: ·)
      apply List.map_congr_left
      intro a hi
      exact window_address (List.all_eq_true.mp checked.1.1 a hi) same
    simp only [observations, operands]
    cases tail with
    | nil => rfl
    | cons next rest =>
      simp only [publicPath, Bool.and_eq_true] at straight
      have pc' : (op.step s).pc = (op.step t).pc := by rw [op.linear_pc straight.1, op.linear_pc straight.1, pc]
      have regs (r : Reg) (hr : r ∈ bases read write) : (op.step s).reg r = (op.step t).reg r := by
        rw [keepsAddress s checked.1.2 r hr, keepsAddress t checked.1.2 r hr, same r hr]
      rw [ih checked.2 straight.2 pc' regs]


abbrev Windows := SizedWindows 32
abbrev phaseChecked := sizedPhaseChecked 32

theorem phase_grants {s : CPU} {read write : List Reg} {ops : List Op} (w : Windows read write s)
    (checked : phaseChecked read write ops = true) : DataGrants ops s :=
  sized_phase_grants w checked

theorem phase_public {s t : CPU} {read write : List Reg} {ops : List Op}
    (checked : phaseChecked read write ops = true) (straight : publicPath ops = true)
    (pc : s.pc = t.pc) (same : ∀ r ∈ bases read write, s.reg r = t.reg r) :
    observations ops s = observations ops t :=
  sized_phase_public checked straight pc same

private def afterAdd (s : CPU) : CPU := execute addCode s
private def afterSub (s : CPU) : CPU := execute subtractCode (afterAdd s)
private def afterSelect (s : CPU) : CPU := execute selectCode (afterSub s)

structure SameAddresses (s t : CPU) : Prop where
  pc : s.pc = t.pc
  left : s.reg 10#5 = t.reg 10#5
  right : s.reg 11#5 = t.reg 11#5
  modulus : s.reg 12#5 = t.reg 12#5
  result : s.reg 13#5 = t.reg 13#5
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem operands_checked : phaseChecked [10, 11] [] addCode = true ∧
    phaseChecked [12] [] subtractCode = true ∧ phaseChecked [] [] selectCode = true ∧
    phaseChecked [] [13] finishCode = true := by decide +kernel

private theorem phase_pcs (s : CPU) : (afterAdd s).pc = s.pc + BitVec.ofNat 64 ((addCode.map Op.width).sum) ∧
    (afterSub s).pc = (afterAdd s).pc + BitVec.ofNat 64 ((subtractCode.map Op.width).sum) ∧
    (afterSelect s).pc = (afterSub s).pc + BitVec.ofNat 64 ((selectCode.map Op.width).sum) :=
  ⟨linear_run_pc addCode s (by decide +kernel), linear_run_pc subtractCode (afterAdd s) (by decide +kernel),
    linear_run_pc selectCode (afterSub s) (by decide +kernel)⟩

private theorem mod_kept (s : CPU) : (afterAdd s).reg 12#5 = s.reg 12#5 := (add_effect s).2.2.2.2.1

private theorem phase_result_register (s : CPU) : (afterSelect s).reg 13#5 = s.reg 13#5 := by
  have check (ops : List Op) (t : CPU) (kept : ops.all (fun op => decide (op.registerTarget ≠ some (13#5))) = true) :
      (execute ops t).reg 13#5 = t.reg 13#5 :=
    run_keeps_register ops t _ (fun op p => of_decide_eq_true (List.all_eq_true.mp kept op p))
  exact (check selectCode _ (by decide +kernel)).trans
    ((check subtractCode _ (by decide +kernel)).trans (check addCode _ (by decide +kernel)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem public_trace {s t : CPU} (same : SameAddresses s t) : observations code s = observations code t := by
  obtain ⟨add, sub, select, finish⟩ := operands_checked
  have addPC : (afterAdd s).pc = (afterAdd t).pc := by rw [(phase_pcs s).1, (phase_pcs t).1, same.pc]
  have subPC : (afterSub s).pc = (afterSub t).pc := by rw [(phase_pcs s).2.1, (phase_pcs t).2.1, addPC]
  have selectPC : (afterSelect s).pc = (afterSelect t).pc := by rw [(phase_pcs s).2.2, (phase_pcs t).2.2, subPC]
  have first := phase_public add (by decide +kernel) same.pc (by
    intro r inside; simp [bases] at inside; rcases inside with rfl | rfl; exacts [same.left, same.right])
  have second := phase_public sub (by decide +kernel) addPC (by
    intro r inside; have eq : r = 12#5 := by simpa [bases] using inside
    subst r; rw [mod_kept, mod_kept, same.modulus])
  have third := phase_public select (by decide +kernel) subPC (by simp [bases])
  have fourth := phase_public finish (by decide +kernel) selectPC (by
    intro r inside; have eq : r = 13#5 := by simpa [bases] using inside
    subst r; rw [phase_result_register, phase_result_register, same.result])
  simpa only [code, observations_append, afterAdd, afterSub, afterSelect, List.append_assoc] using
    congrArg₂ List.append first (congrArg₂ List.append second (congrArg₂ List.append third fourth))

private theorem phase_memory (s : CPU) : (afterAdd s).mem = s.mem ∧ (afterSelect s).mem = s.mem := by
  obtain ⟨_, carry, memory, _, _, _, _⟩ := add_effect s
  obtain ⟨_, borrow, _, memorySub, carrySub, _, _, _⟩ := subtract_effect (afterAdd s)
  have after := (select_effect (afterSub s) _ _ (carrySub.trans carry) borrow).2.1
  exact ⟨memory, after.trans (memorySub.trans memory)⟩

structure CallGrants (s : CPU) : Prop where
  left : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 10#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  right : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 11#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  modulus : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 12#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  result : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.write (s.reg 13#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem call_grants {s : CPU} (grants : CallGrants s) : DataGrants code s := by
  obtain ⟨add, sub, select, finish⟩ := operands_checked
  have input : Windows [10, 11] [] s := by
    refine ⟨?_, by simp⟩
    intro r present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact grants.left
    · exact grants.right
  have modulus : Windows [12] [] (afterAdd s) := by
    refine ⟨?_, by simp⟩
    intro r present off aligned fit
    have eq : r = 12#5 := by simpa using present
    subst r
    rw [mod_kept, (phase_memory s).1]
    exact grants.modulus off aligned fit
  have noAccess : Windows [] [] (afterSub s) := ⟨by simp, by simp⟩
  have output : Windows [] [13] (afterSelect s) := by
    refine ⟨by simp, ?_⟩
    intro r present off aligned fit
    have eq : r = 13#5 := by simpa using present
    subst r
    rw [phase_result_register, (phase_memory s).2]
    exact grants.result off aligned fit
  simp only [code, List.append_assoc, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨phase_grants input add, phase_grants modulus sub, phase_grants noAccess select, phase_grants output finish⟩

end Crypto.Ed25519.ScalarAdd.RISCV64
