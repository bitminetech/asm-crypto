import Proofs.BlsSimpleSwu.RISCVLayout
import Proofs.BlsFp6Mul.RISCVMemoryView

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register view_pc restricted_read64)
open Crypto.Poly1305.RISCV64 (savedOffset savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

/-- Integer save registers and the return link at the public call boundary. -/
structure SerialABI (s out : CPU) : Prop where
  address : out.pc = s.reg 1#5 &&& ~~~(1#64)
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem saved_region_valid {base : Addr} (c : Invocation base) : (saveArea c.cpu).Valid :=
  local_valid c.toResources 2432 104 (by decide)

theorem saved_region_base (s : CPU) : (saveArea s).base = savedBase s := by
  change s.reg 2#5 - 2544#64 + 2432#64 = s.reg 2#5 - 112#64
  bv_omega

theorem snapshot_slot {base : Addr} {out : CPU} (memory : Invocation base)
    (frame : ∀ p, (saveArea memory.cpu).Contains p → out.mem.cells p = (execute capture memory.cpu).mem.cells p)
    (i : Fin 13) :
    out.mem.read64 (memory.cpu.reg 2#5 - 992#64 + savedOffset 880 (frameSlot i.val)) =
      memory.cpu.reg (frameSlot i.val).register := by
  have addr : memory.cpu.reg 2#5 - 992#64 + savedOffset 880 (frameSlot i.val) =
      savedBase memory.cpu + BitVec.ofNat 64 (8 * i.val) := by
    rw [savedOffset, frameSlot_index i]
    simp only [savedBase, BitVec.ofNat_add]
    bv_omega
  rw [addr]
  have held : out.mem.read64 (savedBase memory.cpu + BitVec.ofNat 64 (8 * i.val)) =
      (execute capture memory.cpu).mem.read64 (savedBase memory.cpu + BitVec.ofNat 64 (8 * i.val)) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← saved_region_base]
    exact Crypto.ARM64.Imported.caller_region_contains_offset (saveArea memory.cpu) (saved_region_valid memory)
      (8 * i.val + j.val) (by change 8 * i.val + j.val < 104; have := i.isLt; have := j.isLt; omega)
  rw [held, (capture_effect memory.cpu).memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem serial_abi_of_slots {base : Addr} {out : CPU} (memory : Invocation base)
    (slots : RestoredSlots (memory.cpu.reg 2#5 - 992#64) out)
    (frame : ∀ p, (saveArea memory.cpu).Contains p → out.mem.cells p = (execute capture memory.cpu).mem.cells p) :
    SerialABI memory.cpu out := by
  have first := snapshot_slot memory frame ⟨0, by decide⟩
  have member : ∀ i : Fin 13, frameSlot i.val ∈ frameSlots := by decide +kernel
  exact ⟨slots.address.trans (congrArg (· &&& ~~~(1#64)) first),
    fun i => (slots.register (frameSlot i.val) (member i)).trans (snapshot_slot memory frame i)⟩

#print axioms saved_region_valid
#print axioms saved_region_base
#print axioms snapshot_slot
#print axioms serial_abi_of_slots

end Crypto.BlsSimpleSwu.RISCV64
