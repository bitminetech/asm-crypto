import Proofs.BlsG1Uncompress.RISCVFiniteResources

set_option maxRecDepth 20000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (imageLiteralWords)
open Crypto.BlsFp6Mul.RISCV64 (view_mem view_register restricted_read restricted_write)
open Crypto.Keccak256 (byteLength)

theorem FiniteContext.wrapper {base : Addr} {s : CPU} (h : FiniteContext base s) :
    CodeLoadedAt base (finiteView base s) ∧ CodeGrants riscvInstructions base (finiteView base s) := by
  have place := h.placed .wrapper
  have exec := (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp place.executable
  refine ⟨⟨h.loaded .wrapper, ?_⟩, ⟨h.image.aligned .wrapper, ?_⟩⟩
  · intro i fits
    have yes := exec i (show i < byteLength riscvInstructions + 2 by omega)
    change ((finiteView base s).mem.perm (base + BitVec.ofNat 64 i)).x = true at yes
    simp only [yes, Bool.not_true, Bool.and_false]
  · apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mpr
    intro i fits
    exact exec i (show i < byteLength riscvInstructions + 2 by omega)

theorem FiniteContext.restore_grants {base : Addr} {s : CPU} (h : FiniteContext base s) :
    ∀ slot ∈ frameSlots, (Access.read ((finiteView base s).reg 2#5 + savedOffset 208 slot) .double).permitted
      (finiteView base s).mem = true := by
  intro slot member
  have all : ∀ v ∈ frameSlots, Crypto.HMACSHA256.RISCV64.FrameSlot.index v < 13 := by decide +kernel
  have i := all slot member
  exact finite_view_stack_read (base := base) h.memory .double (208 + 8*slot.index)
    (by change 208 + 8*slot.index + 8 ≤ 320; omega)
    (by change (208 + 8*slot.index) % 8 = 0; omega)

theorem FiniteContext.sign_grant {base : Addr} {s : CPU} (h : FiniteContext base s) :
    (Access.read ((finiteView base s).reg 2#5 + 192#64) .double).permitted (finiteView base s).mem = true :=
  finite_view_stack_read (base := base) h.memory .double 192 (by decide) (by decide)

theorem FiniteContext.output_copy {base : Addr} {s : CPU} (h : FiniteContext base s) (writable : OutputWritable s) :
    OutputCopyAccess (finiteView base s) := by
  have mem := caller_memory_view base h.memory
  have stack := finite_view_region (base := base) h.memory 0 144 (by decide)
  have out := (view_register (finiteScope base s) (finiteReady base s) 18#5).trans
    (finite_entry_state (proofView base s)).2.2.1
  simp only [BitVec.add_zero] at stack
  refine ⟨stack.1, ?_, ?_, ?_, ?_, h.restore_grants⟩
  · rw [out]
    exact mem.outputValid
  · rw [out]
    intro p hit
    exact mem.stackOutput p ⟨stack.2 p hit.2, hit.1⟩
  · intro n hn
    exact finite_view_stack_read (base := base) h.memory .double (8*n) (by change 8*n + 8 ≤ 320; omega)
      (by change (8*n) % 8 = 0; omega)
  · intro n hn
    rw [out]
    let a := s.reg 11#5 + BitVec.ofNat 64 (8*n)
    have grant : (Access.write a .double).permitted (finiteReady base s).mem = true := by
      apply finite_entry_carries_grant
      apply write_region _ _ mem.outputValid (caller_output_view base writable)
      · change 8*n + 8 ≤ 144
        omega
      · exact mem.outputAlign
      · change (8*n) % 8 = 0
        omega
    have hold : ∀ j < 8, (finiteScope base s).exclusive (a + BitVec.ofNat 64 j) := by
      intro j hj
      apply Or.inr
      dsimp only [a]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Crypto.ARM64.Imported.caller_region_contains_offset (callerOutput s) h.memory.outputValid
        (8*n+j) (by change 8*n+j < 144; omega)
    change (Access.write a .double).permitted (finiteView base s).mem = true
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, view_register] at grant ⊢
    rw [view_mem, restricted_write hold]
    exact grant

private theorem finite_copy_view (sc : Crypto.Baseline.BorrowScope) (u : CPU) (old : FiniteCopyAccess u)
    (reads : ∀ n < 6, (Access.read (u.reg 9#5 + BitVec.ofNat 64 (8*n)) .double).permitted
      (Crypto.BlsFp6Mul.RISCV64.view sc u).mem = true)
    (writes : ∀ n < 6, (Access.write (u.reg 2#5 + 144#64 + BitVec.ofNat 64 (8*n)) .double).permitted
      (Crypto.BlsFp6Mul.RISCV64.view sc u).mem = true)
    (readByte : (Access.read (u.reg 2#5 + 144#64) .byte).permitted
      (Crypto.BlsFp6Mul.RISCV64.view sc u).mem = true)
    (writeByte : (Access.write (u.reg 2#5 + 144#64) .byte).permitted
      (Crypto.BlsFp6Mul.RISCV64.view sc u).mem = true) :
    FiniteCopyAccess (Crypto.BlsFp6Mul.RISCV64.view sc u) :=
  ⟨old.sourceValid, old.destValid, old.separate, reads, writes, readByte, writeByte⟩

theorem FiniteContext.copy_input {base : Addr} {s : CPU} (h : FiniteContext base s) :
    FiniteCopyAccess (finiteView base s) := by
  have old := caller_finite_copy (caller_memory_view base h.memory)
  refine finite_copy_view (finiteScope base s) (finiteReady base s) old ?_ ?_
    (by simpa only [view_register] using finite_view_stack_read (base := base) h.memory .byte 144 (by decide) (by decide))
    (by simpa only [view_register] using finite_view_stack_write (base := base) h.memory .byte 144 (by decide) (by decide))
  · intro n hn
    rw [(finite_entry_state (proofView base s)).2.1]
    have grant := old.readWords n hn
    rw [(finite_entry_state (proofView base s)).2.1] at grant
    have held : ∀ j < 8, (finiteScope base s).protected
        (s.reg 10#5 + BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 j) := by
      intro j hj
      apply (finite_scope_protected h.memory _).mpr
      apply Or.inl
      apply Or.inl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Crypto.ARM64.Imported.caller_region_contains_offset (callerInput s) h.memory.inputValid
        (8*n+j) (by change 8*n+j < 48; omega)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes, view_register] at grant ⊢
    rw [view_mem, restricted_read held]
    exact grant
  · intro n hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [view_register] using finite_view_stack_write (base := base) h.memory .double (144 + 8*n)
      (by change 144 + 8*n + 8 ≤ 208; omega) (by change (144 + 8*n) % 8 = 0; omega)

theorem FiniteContext.tail_access {base : Addr} {s : CPU} (h : FiniteContext base s) (writable : OutputWritable s) :
    FiniteZAccess base (finiteView base s) := by
  have dst := finite_view_region (base := base) h.memory 96 48 (by decide)
  refine ⟨h.image.validLiteral .one, dst.1, ?_, ?_, ?_, h.output_copy writable⟩
  · intro p hit
    exact h.literal_apart .one hit.2 (dst.2 p hit.1)
  · intro n hn
    apply read_region _ _ (h.image.validLiteral .one) (h.literal_read .one)
    · change 8*n + 8 ≤ 48
      omega
    · exact h.image.alignedLiteral .one
    · change (8*n) % 8 = 0
      omega
  · intro n hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact finite_view_stack_write (base := base) h.memory .double (96 + 8*n) (by change 96 + 8*n + 8 ≤ 208; omega)
      (by change (96 + 8*n) % 8 = 0; omega)

end Crypto.BlsG1Uncompress.RISCV64
