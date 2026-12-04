import Proofs.X25519Invert.RISCV64Initialization

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)

def savedAddress (s : CPU) (i : Nat) : Addr := s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)

def restoredRegs (s : CPU) : CPU := savedRegs.zipIdx.foldl (fun t (r, i) =>
  t.put r (s.mem.read64 (savedAddress s i))) s

set_option maxRecDepth 8192 in
theorem restore_effect (s : CPU) :
    let out := execute restore s
    out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 + 176#64 ∧ out.pc = s.mem.read64 (savedAddress s 0) &&& ~~~1#64 ∧
      (∀ r, r ≠ 2#5 → out.reg r = (restoredRegs s).reg r) := by
  simp (config := {decide := true}) [restore, savedRegs, restoreRegister, scalar, execute, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, CPU.advance, CPU.put, CPU.reg, restoredRegs, savedAddress, BitVec.add_assoc]
  intro r held
  have other : r.toNat ≠ 2 := fun h => held (BitVec.eq_of_toNat_eq h)
  simp [Vector.getElem_set, other, Ne.symm other]

set_option maxRecDepth 8192 in
theorem restored_value (s : CPU) (i : Fin 13) :
    (restoredRegs s).reg savedRegs[i.val]! = s.mem.read64 (savedAddress s i.val) := by
  fin_cases i <;>
    simp (config := {decide := true}) [restoredRegs, savedRegs, savedAddress, CPU.put, CPU.reg]

set_option maxRecDepth 8192 in
theorem restores_platform (s : CPU) (r : Reg) (outside : r ∉ savedRegs) :
    (restoredRegs s).reg r = s.reg r := by
  have kept (ops : List (Reg × Nat)) (t : CPU) (none : ∀ op ∈ ops, op.1 ≠ r) :
      (ops.foldl (fun cur (dst, i) => cur.put dst (s.mem.read64 (savedAddress s i))) t).reg r = t.reg r := by
    induction ops generalizing t with
    | nil => rfl
    | cons op rest ih =>
      have noAlias := none op List.mem_cons_self
      obtain ⟨dst, i⟩ := op
      simp only [List.foldl_cons]
      rw [ih _ (fun a ha => none a (List.mem_cons_of_mem _ ha))]
      by_cases zero : r = 0#5
      · subst r; rfl
      · simp [Crypto.RISCV64.reg_put, zero, Ne.symm noAlias]
  apply kept
  intro op inside
  intro aliasing
  apply outside
  rw [← aliasing]
  have projected := List.mem_map_of_mem (f := Prod.fst) inside
  have registers : savedRegs.zipIdx.map Prod.fst = savedRegs := by decide +kernel
  rwa [registers] at projected

end Crypto.X25519.Invert.RISCV64
