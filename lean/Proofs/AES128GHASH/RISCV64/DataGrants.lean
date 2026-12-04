import Proofs.AES128GHASH.RISCV64.MemoryFragment
import Proofs.AES128GHASH.RISCV64.Entry
import Proofs.AES128GHASH.RISCV64.Prepare
import Proofs.AES128GHASH.RISCV64.ReturnValues

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op)

theorem map_run (ops : List Op) (s : CPU) :
    runGhash (ops.map GhashOp.aes) s = runDecoded ops s := by
  simp only [runGhash, runDecoded, List.foldl_map, GhashOp.step]

theorem run_append_grants (a b : List GhashOp) (s : CPU) :
    runGhash (a ++ b) s = runGhash b (runGhash a s) := by
  simp only [runGhash, List.foldl_append]

theorem operand_grants_append (a b : List GhashOp) (s : CPU) :
    OperandGrants (a ++ b) s ↔ OperandGrants a s ∧ OperandGrants b (runGhash a s) := by
  induction a generalizing s with
  | nil => simp [OperandGrants, runGhash]
  | cons op rest ih =>
    simp only [List.cons_append, OperandGrants, ih, runGhash, List.foldl_cons, and_assoc]

theorem operand_grants_map_append (a b : List Op) (s : CPU) :
    OperandGrants ((a ++ b).map GhashOp.aes) s ↔
      OperandGrants (a.map GhashOp.aes) s ∧ OperandGrants (b.map GhashOp.aes) (runDecoded a s) := by
  rw [List.map_append, operand_grants_append, map_run]

theorem register_grants {ops : List GhashOp} (registered : ops.all GhashOp.fetchOnly = true)
    (s : CPU) : OperandGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at registered
    exact ⟨by rw [(op.register_effect registered.1 s).1]; rfl, ih registered.2 _⟩

theorem GhashOp.permitted_after (op : GhashOp) (s : CPU) (a : Access)
    (granted : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases op with
  | mask => exact granted
  | aes op => exact op.permitted_after s a granted

theorem grant_after (ops : List GhashOp) (s : CPU) (a : Access)
    (granted : a.permitted s.mem = true) : a.permitted (runGhash ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact granted
  | cons op rest ih => exact ih (op.step s) (op.permitted_after s a granted)

private theorem load_start_grant (s : CPU) (d base : Reg) (off : Addr)
    (allowed : (Access.read (s.reg base + off) .byte).permitted s.mem = true) :
    OperandGrants ((loadStart d base off).map GhashOp.aes) s := by
  refine ⟨?_, trivial⟩
  change ((Access.read (s.reg base + off) .byte).permitted s.mem && true) = true
  exact Bool.and_eq_true_iff.mpr ⟨allowed, rfl⟩

private theorem append_byte_grant (s : CPU) (d base temp : Reg) (off : Addr)
    (different : base ≠ d)
    (allowed : (Access.read (s.reg base + off) .byte).permitted s.mem = true) :
    OperandGrants ((appendByteCode d base temp off).map GhashOp.aes) s := by
  have same : ((s.advance 2).put d (s.reg d <<< 8)).reg base = s.reg base := by
    by_cases zero : base = 0
    · subst base
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp only [Crypto.RISCV64.reg_put, if_neg zero, if_neg different, Crypto.RISCV64.reg_advance]
  refine ⟨rfl, ?_, rfl, trivial⟩
  change ((Access.read (((s.advance 2).put d (s.reg d <<< 8)).reg base + off) .byte).permitted s.mem && true) = true
  rw [same]
  exact Bool.and_eq_true_iff.mpr ⟨allowed, rfl⟩

theorem load_window_grants (s : CPU) (d base temp : Reg) (off : Addr) (n : Nat)
    (layout : LoadRegs d base temp)
    (grant : ∀ i ≤ n, (Access.read (s.reg base + off + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants ((loadStart d base off ++ loadSuffix d base temp off n).map GhashOp.aes) s := by
  induction n with
  | zero =>
    have first : (Access.read (s.reg base + off + 0#64) .byte).permitted s.mem = true := grant 0 (by decide)
    rw [BitVec.add_zero] at first
    exact load_start_grant s d base off first
  | succ n ih =>
    rw [loadSuffix, ← List.append_assoc, operand_grants_map_append]
    refine ⟨ih (fun i hi => grant i (by omega)), ?_⟩
    obtain ⟨_, pointer, mem, _⟩ := read_be_effect s d base temp off layout n
    let mid := runDecoded (loadStart d base off ++ loadSuffix d base temp off n) s
    have keepPointer : mid.reg base = s.reg base := pointer
    have keepMemory : mid.mem = s.mem := mem
    apply append_byte_grant mid d base temp _ layout.baseDst
    rw [keepPointer, keepMemory, ← BitVec.add_assoc]
    exact grant _ (by omega)

theorem load_be_grants (s : CPU) (d base temp : Reg) (off : Addr)
    (layout : LoadRegs d base temp)
    (grant : ∀ i < 8, (Access.read (s.reg base + off + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    OperandGrants ((loadBE d base temp off).map GhashOp.aes) s :=
  load_window_grants s d base temp off 7 layout (fun i hi => grant i (by omega))

#print axioms load_be_grants
end AES128GHASH.RV64
