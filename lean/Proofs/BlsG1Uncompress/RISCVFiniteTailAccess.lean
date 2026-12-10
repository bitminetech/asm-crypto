import Proofs.BlsG1Uncompress.RISCVFiniteResources

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (imageLiteralWords)

theorem FiniteContext.wrapper {base : Addr} {s : CPU} (h : FiniteContext base s) :
    CodeLoadedAt base (finiteView base s) ∧ CodeGrants riscvInstructions base (finiteView base s) := by
  obtain ⟨_, front⟩ := h.front
  have image := caller_image_view h.image
  exact front.keeps_code (caller_wrapper_loaded image) (caller_wrapper_grants image)

theorem FiniteContext.restore_grants {base : Addr} {s : CPU} (h : FiniteContext base s) :
    ∀ slot ∈ frameSlots, (Access.read ((finiteView base s).reg 2#5 + savedOffset 208 slot) .double).permitted
      (finiteView base s).mem = true := by
  intro slot member
  rw [(finite_entry_state (proofView base s)).1]
  exact finite_entry_carries_grant (proofView base s) _
    (caller_restore_grants (caller_memory_view base h.memory) slot member)

theorem FiniteContext.sign_grant {base : Addr} {s : CPU} (h : FiniteContext base s) :
    (Access.read ((finiteView base s).reg 2#5 + 192#64) .double).permitted (finiteView base s).mem = true :=
  finite_stack_read (caller_memory_view base h.memory) .double 192 (by decide) (by decide)

theorem FiniteContext.output_copy {base : Addr} {s : CPU} (h : FiniteContext base s) (writable : OutputWritable s) :
    OutputCopyAccess (finiteView base s) := by
  have mem := caller_memory_view base h.memory
  have stack := finite_stack_region mem 0 144 (by decide)
  have out := (finite_entry_state (proofView base s)).2.2.1
  simp only [BitVec.add_zero] at stack
  refine ⟨stack.1, ?_, ?_, ?_, ?_, h.restore_grants⟩
  · rw [out]
    exact mem.outputValid
  · rw [out]
    intro p hit
    exact mem.stackOutput p ⟨stack.2 p hit.2, hit.1⟩
  · intro n hn
    exact finite_stack_read mem .double (8*n) (by change 8*n + 8 ≤ 320; omega)
      (by change (8*n) % 8 = 0; omega)
  · intro n hn
    rw [out]
    apply finite_entry_carries_grant
    apply write_region _ _ mem.outputValid (caller_output_view base writable)
    · change 8*n + 8 ≤ 144
      omega
    · exact mem.outputAlign
    · change (8*n) % 8 = 0
      omega

theorem FiniteContext.tail_access {base : Addr} {s : CPU} (h : FiniteContext base s) (writable : OutputWritable s) :
    FiniteZAccess base (finiteView base s) := by
  have mem := caller_memory_view base h.memory
  have dst := finite_stack_region mem 96 48 (by decide)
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
    exact finite_stack_write mem .double (96 + 8*n) (by change 96 + 8*n + 8 ≤ 320; omega)
      (by change (96 + 8*n) % 8 = 0; omega)

end Crypto.BlsG1Uncompress.RISCV64
