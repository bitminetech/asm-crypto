import Proofs.BlsSkToPk.RISCVSailTransfer

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr BorrowAgreement)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read restricted_write restricted_exec
  restricted_read8 restricted_read64 view view_mem)
open Crypto.ARM64.Imported (canRead_cells_eq canWrite_cells_eq canExec_cells_eq read8_of_cell)
open Crypto.BlsG1Compress.RISCV64 (scope Caller codeMember constantsMember limbs_view)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

structure Visible (sc : BorrowScope) (s t : CPU) : Prop where
  pc : s.pc = t.pc
  regs : s.regs = t.regs
  cells : ∀ p, sc.protected p → s.mem.cells p = (restrictMem sc t.mem).cells p

theorem owned (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) (h : sc.exclusive p) :
    (restrictMem sc m).cells p = m.cells p := by
  simp [restrictMem,restrictPerm,show sc.protected p from .inr h,h]

variable {sc : BorrowScope} {s t u : CPU}

theorem visible (eq : s = view sc u) (a : BorrowAgreement sc.protected u t) : Visible sc s t := by
  subst s
  refine ⟨a.pc,a.registers,?_⟩
  intro p hit
  simp only [view_mem,restrictMem,a.memory p hit]

theorem Visible.reg (v : Visible sc s t) (i) : s.reg i = t.reg i := by rw [CPU.reg,CPU.reg,v.regs]

theorem Visible.owned (v : Visible sc s t) (p) (hit : sc.exclusive p) : s.mem.cells p = t.mem.cells p :=
  (v.cells p (.inr hit)).trans (Crypto.BlsSkToPk.RISCV64.owned sc t.mem p hit)

theorem only_byte (sc : BorrowScope) (p : Addr) (hit : sc.protected p) :
    ∀ i < 1, sc.protected (p+BitVec.ofNat 64 i) := by
  intro i lt
  simp [show i = 0 by omega,hit]

theorem Visible.read (v : Visible sc s t) (p) (hit : sc.protected p) :
    s.mem.canRead p 1 = t.mem.canRead p 1 :=
  (canRead_cells_eq _ _ p 1 (fun i lt => v.cells _ (only_byte _ p hit i lt))).trans
    (restricted_read (only_byte _ p hit))

theorem Visible.write (v : Visible sc s t) (p) (hit : sc.exclusive p) :
    s.mem.canWrite p 1 = t.mem.canWrite p 1 := by
  apply canWrite_cells_eq
  intro i lt
  apply v.owned
  simp [show i = 0 by omega,hit]

theorem Visible.exec (v : Visible sc s t) (p : Addr) (n : Nat)
    (hit : ∀ i < n, sc.protected (p+BitVec.ofNat 64 i)) :
    s.mem.canExec p n = t.mem.canExec p n :=
  (canExec_cells_eq _ _ p n (fun i lt => v.cells _ (hit i lt))).trans (restricted_exec hit)

theorem Visible.byte (v : Visible sc s t) (p) (hit : sc.protected p) : s.mem.read8 p = t.mem.read8 p :=
  (read8_of_cell _ (v.cells p hit)).trans (restricted_read8 _ _ _)

theorem Visible.point (v : Visible sc s t) (p) (valid : (pointRegion p).Valid)
    (hit : ∀ q, (pointRegion p).Contains q → sc.exclusive q) :
    pointValue s.mem p = pointValue t.mem p :=
  BlsG1Add.Standard.RISCV64.point_agrees _ _ _ valid (fun q x => v.owned q (hit q x))

def subScope (base : Addr) (u : CPU) (sc : BorrowScope) :=
  (∀ p, (scope base u).protected p → sc.protected p) ∧
  (∀ p, (scope base u).exclusive p → sc.exclusive p)

theorem contained (r : Resources s) (h : AtCompress s t) :
    subScope (compressBase s.pc) t (scopeAt s) ∧
    ∀ p, (BlsG1Compress.RISCV64.input t).Contains p → (scopeAt s).exclusive p := by
  have inp (p) (hit : (BlsG1Compress.RISCV64.input t).Contains p) : (scopeAt s).exclusive p := by
    rw [h.parts.2.1] at hit
    exact .inl (r.good.inside 2224 144 (by change _ ≤ 2480;decide) p hit)
  have output (p) (hit : (scope (compressBase s.pc) t).exclusive p) : (scopeAt s).exclusive p := by
    rcases hit with x|x
    · rw [h.parts.2.2] at x;exact .inr x
    · rw [h.parts.1] at x
      exact .inl (r.good.inside 448 1600 (by change _ ≤ 2480;decide) p x)
  refine ⟨⟨?_,output⟩,inp⟩
  intro p hit
  rcases hit with (⟨i,x⟩|x|x)|x
  · rw [BlsG1Compress.RISCV64.codeArea,BlsG1Compress.RISCV64.sk_address _ s t i] at x
    exact .inl (static_shared s p (.inl ⟨i,x⟩))
  · rw [BlsG1Compress.RISCV64.sk_constants _ s t p] at x
    exact .inl (static_shared s p (.inr x))
  · exact .inr (inp p x)
  · exact .inr (output p x)

end Crypto.BlsSkToPk.RISCV64
