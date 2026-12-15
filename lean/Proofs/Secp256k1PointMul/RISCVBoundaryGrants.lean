import Proofs.Secp256k1PointMul.RISCVBoundary
import Proofs.Secp256k1PointAdd.RISCVCaller

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (DataGrants Op observations execute)
open Crypto.Secp256k1.PointAdd.RISCV64 (CopyLayout copies source destination copy_data)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem grants_liftPoly (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (data : Crypto.Poly1305.RISCV64.DataGrants ops s) : DataGrants (liftPoly ops) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op ops ih =>
    exact ⟨data.1, ih _ data.2⟩

theorem copy_grants (shape : CopyLayout) (s : CPU) (n : Nat)
    (read : ∀ i < n, (Access.read ((source shape s).base + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (write : ∀ i < n, (Access.write ((destination shape s).base + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (liftPoly (copies shape n)) s := by
  apply grants_liftPoly
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [copy_data]
  intro access present
  obtain ⟨i, bounded, present⟩ := List.mem_flatMap.mp present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact read i (List.mem_range.mp bounded)
  · exact write i (List.mem_range.mp bounded)

theorem save_grants (s : CPU) (canWrite : ∀ j : Fin 13,
    (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val)) .double).permitted s.mem = true) :
    DataGrants saveCode s := by
  apply grants_liftPoly
  apply Crypto.Poly1305.RISCV64.data_grants_of_events
  rw [Crypto.Poly1305.RISCV64.caller_enter_data]
  intro access present
  obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp present
  have bounds : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
  have addr : Crypto.Poly1305.RISCV64.reservedStack s 288 + Crypto.Poly1305.RISCV64.savedOffset 288 slot =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * slot.index) := by
    unfold Crypto.Poly1305.RISCV64.savedOffset
    rw [BitVec.ofNat_add]
    change s.reg 2#5 - 400#64 + (288#64 + BitVec.ofNat 64 (8 * slot.index)) = _
    bv_omega
  rw [addr]
  exact canWrite ⟨slot.index, bounds _ inside⟩

theorem pointers_grants (s : CPU) : DataGrants enterPointers s :=
  ⟨rfl, rfl, rfl, rfl, trivial⟩

theorem seed_grants (s : CPU) : DataGrants seedIndex s := ⟨rfl, trivial⟩

end Crypto.Secp256k1.PointMul.RISCV64
