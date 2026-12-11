import Proofs.X25519Cswap.RISCV64Serial
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.AES128CTR.RISCV64EncryptRegions
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.X25519Cswap.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op CodeGrants loaded Replay fragment_replay execute observations PublicFlow publicPath public_path)
open Crypto.AES128CTR.RISCV64 (FixedOperands DataOperand word_region_read word_region_write)

structure FieldAccess (s : CPU) : Prop where
  layout : FieldRegions (s.reg 10) (s.reg 11)
  leftAligned : (s.reg 10).toNat % 8 = 0
  rightAligned : (s.reg 11).toNat % 8 = 0
  leftRead : ∀ p, (fieldRegion (s.reg 10)).Contains p → s.mem.canRead p 1 = true
  rightRead : ∀ p, (fieldRegion (s.reg 11)).Contains p → s.mem.canRead p 1 = true
  leftWrite : ∀ p, (fieldRegion (s.reg 10)).Contains p → s.mem.canWrite p 1 = true
  rightWrite : ∀ p, (fieldRegion (s.reg 11)).Contains p → s.mem.canWrite p 1 = true

private theorem lower_grants (s : CPU) (ops : List Op)
    (grant : Crypto.AES128CTR.RISCV64.DataGrants (ops.map Crypto.AES128CTR.RISCV64.Op.core) s) :
    Crypto.Poly1305.RISCV64.DataGrants ops s := by
  induction ops generalizing s with
  | nil => exact trivial
  | cons i tail ih =>
    exact ⟨grant.1, ih _ grant.2⟩

private def allowedAddress (a : DataOperand) : Bool :=
  decide ((a.base = 10#5 ∨ a.base = 11#5) ∧ a.width = .double ∧
    a.offset.toNat % 8 = 0 ∧ a.offset.toNat + 8 ≤ 32)

private theorem body_grants (s : CPU) (access : FieldAccess s) :
    Crypto.AES128CTR.RISCV64.DataGrants (body.map Crypto.AES128CTR.RISCV64.Op.core) s := by
  apply Crypto.AES128CTR.RISCV64.DataGrants.of_fixed_operands _ _ [10#5, 11#5]
    (FixedOperands.of_check (by decide +kernel))
  intro op member a addr
  have shapes : (body.map Crypto.AES128CTR.RISCV64.Op.core).all (fun i => (i.memoryOperand.map allowedAddress).getD true) = true := by
    decide +kernel
  have good := List.all_eq_true.mp shapes op member
  rw [addr] at good
  have proof : (a.base = 10#5 ∨ a.base = 11#5) ∧ a.width = .double ∧
      a.offset.toNat % 8 = 0 ∧ a.offset.toNat + 8 ≤ 32 := of_decide_eq_true good
  have word : BitVec.ofNat 64 a.offset.toNat = a.offset := BitVec.ofNat_toNat 64 a.offset
  unfold DataOperand.access
  rcases proof.1 with left | right
  · rw [left, proof.2.1]
    cases writes : a.write
    · simp only [Bool.false_eq_true, if_false]
      rw [← word]
      exact word_region_read s _ access.layout.leftValid access.leftRead _ proof.2.2.2 access.leftAligned proof.2.2.1
    · simp only [if_true]
      rw [← word]
      exact word_region_write s _ access.layout.leftValid access.leftWrite _ proof.2.2.2 access.leftAligned proof.2.2.1
  · rw [right, proof.2.1]
    cases writes : a.write
    · simp only [Bool.false_eq_true, if_false]
      rw [← word]
      exact word_region_read s _ access.layout.rightValid access.rightRead _ proof.2.2.2 access.rightAligned proof.2.2.1
    · simp only [if_true]
      rw [← word]
      exact word_region_write s _ access.layout.rightValid access.rightWrite _ proof.2.2.2 access.rightAligned proof.2.2.1

private theorem grants (s : CPU) (access : FieldAccess s) : Crypto.Poly1305.RISCV64.DataGrants code s := by
  have split : code = body ++ returnCode := rfl
  apply lower_grants
  rw [split, List.map_append, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨body_grants s access, Crypto.AES128CTR.RISCV64.DataGrants.no_memory _ _ (by decide +kernel)⟩

theorem native {base : Addr} (s : CPU) (access : FieldAccess s) (pc : s.pc = base)
    (imageLoaded : loaded instructions base s) (entry : CodeGrants instructions base s) :
    ∃ events, Replay instructions base s code events (execute code s) :=
  fragment_replay image_checked (by simpa using pc) imageLoaded entry (grants s access)

theorem public_trace {base : Addr} {s t outS outT : CPU} {left right : List (List Access)}
    (one : Replay instructions base s code left outS) (other : Replay instructions base t code right outT)
    (same : PublicFlow [1#5, 10#5, 11#5] s t) : left = right := by
  rw [one.observations_eq, other.observations_eq]
  exact (public_path (after := [1#5, 11#5]) (by decide +kernel) same).1

end Crypto.X25519Cswap.RISCV64
