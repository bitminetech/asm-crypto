import Proofs.BlsFp2Sqrt.RISCVEntry
import Proofs.BlsFp2Sqrt.RISCVGeometry
import Proofs.RISCV64.RegionPermissions

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access InRegion reg_advance reg_put reg_write)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.ARM64.Imported (caller_region_write)

private theorem save_grants (s : CPU) (slots : List (Addr × Reg))
    (permission : ∀ off r, (off,r) ∈ slots →
      (Access.write (s.reg 2 + off) .double).permitted s.mem = true) :
    DataGrants (savePacket slots) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons entry rest ih =>
    obtain ⟨off,r⟩ := entry
    let op := storeSlot r off
    change DataGrants (op :: savePacket rest) s
    refine ⟨?_, ih (op.step s) ?_⟩
    · change ((Access.write (s.reg 2 + off) .double).permitted s.mem && true) = true
      rw [Bool.and_true]
      exact permission off r List.mem_cons_self
    intro d q belongs
    have equal : (op.step s).reg 2 = s.reg 2 := by
      rw [step_store]
      rw [reg_write, reg_advance]
    rw [equal]
    exact op.permitted_after s _ (permission d q (List.mem_cons_of_mem _ belongs))

private theorem stack_save_rights {base : Addr} (c : Invocation base) {off : Addr} {r : Reg}
    (saved : (off,r) ∈ savedSlots) :
    (Access.write ((workArea c.cpu).base + off) .double).permitted c.cpu.mem = true := by
  have room : off.toNat + 8 ≤ 304 ∧ off.toNat % 8 = 0 := by
    simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at saved
    rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h.1] <;> decide
  have addr : (workArea c.cpu).base + off =
      (frame c.cpu).base + BitVec.ofNat 64 (1120 + off.toNat) := by
    change (frame c.cpu).base + BitVec.ofNat 64 1120 + off = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have inside : InRegion (frame c.cpu).base 1424 ((workArea c.cpu).base + off) .double :=
    ⟨1120 + off.toNat, by change 1120 + off.toNat + 8 ≤ 1424; omega,
      by change (1120 + off.toNat) % 8 = 0; omega, addr⟩
  apply inside.permitted_write (frame_aligned c)
  have grant := caller_region_write c.cpu.mem (frame c.cpu) (frame_valid c) c.writeStack
    0 1424 (by change 0 + 1424 ≤ 1424; decide)
  simpa only [BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl] using grant

private theorem capture_grants {base : Addr} (c : Invocation base) : DataGrants capture c.cpu := by
  unfold capture
  rw [data_grants_append, data_grants_append]
  refine ⟨⟨⟨rfl, trivial⟩, ?_⟩, ?_⟩
  · change DataGrants (savePacket savedSlots) ((addImmediate 2 2 (-304#64) 2).step c.cpu)
    apply save_grants
    intro off r saved
    have sp : ((addImmediate 2 2 (-304#64) 2).step c.cpu).reg 2 = (workArea c.cpu).base := by
      rw [step_addi, reg_put, reg_advance, work_address, BitVec.sub_eq_add_neg]
      rfl
    rw [sp]
    exact (addImmediate 2 2 (-304#64) 2).permitted_after c.cpu _ (stack_save_rights c saved)
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩

theorem capture_run {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (observations capture c.cpu) (runDecoded capture c.cpu) :=
  fragment_replay capture_code (by rw [c.pc, BitVec.add_zero]) (c.encoded .wrapper)
    ((Mapped.initial c).grants c .wrapper) (capture_grants c)

end Crypto.BlsFp2Sqrt.RISCV64
