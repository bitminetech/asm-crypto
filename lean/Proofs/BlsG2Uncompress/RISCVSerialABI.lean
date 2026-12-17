import Proofs.BlsG2Uncompress.RISCVCallerMemory
import Proofs.BlsG2Uncompress.RISCVReturn
import Proofs.BlsFp6Mul.RISCVMemoryView

set_option maxRecDepth 20000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register view_pc restricted_read64)
open Crypto.Poly1305.RISCV64 (savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

/-- Integer save registers and the return link at the public call boundary. -/
structure SerialABI (s out : CPU) : Prop where
  address : out.pc = s.reg 1#5 &&& ~~~(1#64)
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem RestoredSlots.restore_view {frame : Addr} {small out : CPU} {sc : Crypto.Baseline.BorrowScope}
    (slots : RestoredSlots frame small) (seen : small = view sc out) : RestoredSlots frame out := by
  refine ⟨?_, ?_⟩
  · have address := slots.address
    rwa [seen, view_pc, view_mem, restricted_read64] at address
  · intro slot member
    have eq := slots.register slot member
    rwa [seen, view_register, view_mem, restricted_read64] at eq

theorem snapshot_slot {s out : CPU} (memory : CallerMemory s)
    (frame : ∀ p, (captureSavedRegion s).Contains p → out.mem.cells p = (execute capture s).mem.cells p)
    (i : Fin 13) :
    out.mem.read64 (s.reg 2#5 - 512#64 + savedOffset 400 (frameSlot i.val)) =
      s.reg (frameSlot i.val).register := by
  have addr : s.reg 2#5 - 512#64 + savedOffset 400 (frameSlot i.val) =
      savedBase s + BitVec.ofNat 64 (8 * i.val) := by
    rw [savedOffset, frameSlot_index i]
    simp only [savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr]
  have held : out.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (execute capture s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset (captureSavedRegion s) (saved_region_valid memory)
      (8 * i.val + j.val) (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  rw [held, (capture_effect s).memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem serial_abi_of_slots {s out : CPU} (memory : CallerMemory s)
    (slots : RestoredSlots (s.reg 2#5 - 512#64) out)
    (frame : ∀ p, (captureSavedRegion s).Contains p → out.mem.cells p = (execute capture s).mem.cells p) :
    SerialABI s out := by
  have first := snapshot_slot memory frame ⟨0, by decide⟩
  have member : ∀ i : Fin 13, frameSlot i.val ∈ frameSlots := by decide +kernel
  exact ⟨slots.address.trans (congrArg (· &&& ~~~(1#64)) first),
    fun i => (slots.register (frameSlot i.val) (member i)).trans (snapshot_slot memory frame i)⟩

theorem SerialABI.view_origin {s out : CPU} {sc : Crypto.Baseline.BorrowScope}
    (abi : SerialABI (view sc s) out) : SerialABI s out :=
  ⟨abi.address, abi.saved⟩

theorem SerialABI.same_control {s t u : CPU} (abi : SerialABI s t)
    (pc : t.pc = u.pc) (register : ∀ r, t.reg r = u.reg r) : SerialABI s u :=
  ⟨pc.symm.trans abi.address, fun i => (register _).symm.trans (abi.saved i)⟩

#print axioms RestoredSlots.restore_view
#print axioms snapshot_slot
#print axioms serial_abi_of_slots
#print axioms SerialABI.view_origin
#print axioms SerialABI.same_control

end Crypto.BlsG2Uncompress.RISCV64
