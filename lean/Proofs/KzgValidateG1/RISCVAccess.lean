import Proofs.KzgValidateG1.RISCVBlocks

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (Addr CPU Access memoryEvent Width)
open Crypto.KzgValidateG1.Image (riscvInstructions)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.BlsG1Uncompress.RISCV64 (read_region write_region)

theorem owned_fetch {scope : BorrowScope} {base : Addr} {s : CPU}
    (resources : Resources base s)
    (inside : ∀ p, (wrapperArea base).Contains p → scope.shared p)
    {i n : Nat} (fit : i + n ≤ byteLength riscvInstructions + 2) :
    CallAccess scope (memoryEvent (.fetch (base + BitVec.ofNat 64 i) n)) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩
  intro p read
  obtain ⟨j,bound,rfl⟩ := read
  apply Or.inl
  apply inside
  simp only [Access.span] at bound ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset (wrapperArea base) resources.placement.window.noWrap _
    (by change i + j < byteLength riscvInstructions + 2; omega)

theorem can_fetch {base : Addr} {t : CPU} {i width : Nat}
    (code : t.mem.canExec base (byteLength riscvInstructions + 2) = true)
    (align : base.toNat % 2 = 0) (even : i % 2 = 0) (range : i + width ≤ byteLength riscvInstructions + 2) :
    (Access.fetch (base + BitVec.ofNat 64 i) width).permitted t.mem = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, ?_⟩
  · apply beq_iff_eq.mpr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp code _ (by omega)

theorem owned_read {scope : BorrowScope} {region : Region} {i : Nat} {w : Width}
    (valid : region.Valid) (within : ∀ p, region.Contains p → scope.protected p)
    (fits : i + w.bytes ≤ region.bytes) :
    CallAccess scope (memoryEvent (.read (region.base + BitVec.ofNat 64 i) w)) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩
  intro p read
  obtain ⟨j,bound,rfl⟩ := read
  simp only [Access.span] at bound ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact within _ (caller_region_contains_offset region valid _ (by omega))

theorem owned_write {scope : BorrowScope} {region : Region} {i : Nat} {w : Width}
    (valid : region.Valid) (within : ∀ p, region.Contains p → scope.exclusive p)
    (fits : i + w.bytes ≤ region.bytes) :
    CallAccess scope (memoryEvent (.write (region.base + BitVec.ofNat 64 i) w)) := by
  refine ⟨fun _ h => h.elim, ?_, fun _ h => h, fun _ h => h⟩
  intro p write
  obtain ⟨j,bound,rfl⟩ := write
  simp only [Access.span] at bound ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact within _ (caller_region_contains_offset region valid _ (by omega))

theorem owned_half {scope : BorrowScope} {region : Region} {i : Nat}
    (valid : region.Valid) (within : ∀ p, region.Contains p → scope.protected p)
    (fits : i + 2 ≤ region.bytes) :
    CallAccess scope (halfRead (region.base + BitVec.ofNat 64 i)) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩
  intro p read
  obtain ⟨j,bound,rfl⟩ := read
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact within _ (caller_region_contains_offset region valid _ (by omega))

theorem can_half {region : Region} {i : Nat} {s : CPU}
    (valid : region.Valid) (ready : ∀ p, region.Contains p → s.mem.canRead p 1 = true)
    (fits : i + 2 ≤ region.bytes) (align : region.base.toNat % 2 = 0) (offset : i % 2 = 0) :
    (region.base + BitVec.ofNat 64 i).toNat % 2 = 0 ∧
      s.mem.canRead (region.base + BitVec.ofNat 64 i) 2 = true := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · exact Crypto.ARM64.Imported.caller_region_read s.mem region valid ready i 2 fits

/-- Byte-level authority supplied by the caller for arbitrary retained wrapper states. -/
structure Ready {base : Addr} {s : CPU} (r : Resources base s) (t : CPU) : Prop where
  code : t.mem.canExec base (byteLength riscvInstructions + 2) = true
  readInput : ∀ p, (BlsKeyValidatePoint.RISCV64.callerInput s).Contains p → t.mem.canRead p 1 = true
  readLiteral : ∀ p, (literalArea base).Contains p → t.mem.canRead p 1 = true
  readStack : ∀ p, (fullStack s).Contains p → t.mem.canRead p 1 = true
  writeStack : ∀ p, (fullStack s).Contains p → t.mem.canWrite p 1 = true
  writeOutput : ∀ p, (output s).Contains p → t.mem.canWrite p 1 = true

theorem Resources.ready {base : Addr} {s : CPU} (r : Resources base s) : Ready r s :=
  ⟨r.placement.executable, r.readInput, r.readLiteral, r.readStack, r.writeStack, r.writeOutput⟩

theorem Plan.canRead {base : Addr} {scope : BorrowScope} {t u : CPU} {es : List Event}
    (plan : Plan base scope t es u) (p : Addr) (n : Nat) (h : t.mem.canRead p n = true) :
    u.mem.canRead p n = true := by
  induction plan with
  | nil => exact h
  | @cons z _ op _ _ _ _ _ _ latest =>
    apply latest
    cases op with
    | baseline op => exact op.keeps_read z _ _ h
    | loadUnsignedHalf => exact h

theorem Ready.planned {base : Addr} {s t u : CPU} {r : Resources base s}
    {es : List Event} (ready : Ready r t)
    (plan : Plan base (scopeAt base s) t es u) : Ready r u := by
  have perms := plan.perm
  have read := plan.canRead
  refine ⟨?_, fun p x => read _ _ (ready.readInput p x), fun p x => read _ _ (ready.readLiteral p x),
    fun p x => read _ _ (ready.readStack p x), ?_, ?_⟩
  · simpa only [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perms] using ready.code
  · intro p x
    simpa only [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perms] using ready.writeStack p x
  · intro p x
    simpa only [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perms] using ready.writeOutput p x

end Crypto.KzgValidateG1.RISCV64
