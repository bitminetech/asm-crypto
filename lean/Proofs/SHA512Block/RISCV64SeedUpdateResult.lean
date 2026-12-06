import Proofs.SHA512Block.RISCV64SeedUpdateSail

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.ARM64.Imported (address_reconstruct address_delta read8_of_cell write64_cells_outside)

def contextCount (s : CPU) := s.reg 10#5 + 64#64
def contextBuffer (s : CPU) := s.reg 10#5 + 72#64

structure SeedUpdateInput (s : CPU) : Prop where
  noBytes : s.mem.read64 (contextCount s) = 0#64
  length : s.mem.read64 (s.reg 11#5 + 16#64) = 32#64
  copyDisjoint : ∀ i < 32, 32 ≤ (seedUpdateInput s + BitVec.ofNat 64 i - contextBuffer s).toNat
  countDisjoint : ∀ i < 32, 8 ≤ (seedUpdateInput s + BitVec.ofNat 64 i - contextCount s).toNat

structure SeedUpdateData (s out : CPU) : Prop where
  pc : out.pc = s.pc + 146#64
  count : out.mem.read64 (contextCount s) = 32#64
  bytes : ∀ i < 32, out.mem.read8 (contextBuffer s + BitVec.ofNat 64 i) =
    s.mem.read8 (seedUpdateInput s + BitVec.ofNat 64 i)
  frame : ∀ p, 8 ≤ (p - contextCount s).toNat → 32 ≤ (p - contextBuffer s).toNat →
    out.mem.cells p = s.mem.cells p
  context : out.reg 8#5 = s.reg 10#5
  stack : out.reg 2#5 = s.reg 2#5

private theorem countOutsideBuffer (s : CPU) (i : Fin 8) :
    32 ≤ (contextCount s + BitVec.ofNat 64 i.val - contextBuffer s).toNat := by
  have bound := i.isLt
  have fixed : ∀ j : Fin 8, 32 ≤
      (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat := by decide +kernel
  have cancel (a b c d : Addr) : a + b + c - (a + d) = b + c - d := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      a + b + c = (b + c) + a := by ac_rfl
      _ = ((b + c - d) + d) + a := by rw [BitVec.sub_add_cancel]
      _ = (b + c - d) + (a + d) := by ac_rfl
  have offset : contextCount s + BitVec.ofNat 64 i.val - contextBuffer s =
      64#64 + BitVec.ofNat 64 i.val - 72#64 := cancel _ _ _ _
  rw [offset]
  exact fixed i

private theorem seedUpdateData_transport (s before copied : CPU) (ready : SeedUpdateInput s)
    (setup : SeedUpdatePrefixView s before) (copy : SeedCopyPrefix before copied 32) :
    SeedUpdateData s (copied.advance 20) := by
  have start : before.reg 9#5 = seedUpdateInput s := setup.src
  have buf : before.reg 7#5 = contextBuffer s := setup.dst
  have mem : before.mem = s.mem.write64 (contextCount s) 32#64 := setup.updated
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Crypto.RISCV64.pc_advance, show copied.pc = _ from copy.pc, show before.pc = _ from setup.pc,
      BitVec.add_assoc]
    rfl
  · change copied.mem.read64 (contextCount s) = _
    have equal : copied.mem.read64 (contextCount s) = before.mem.read64 (contextCount s) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      apply copy.outside
      rw [buf]
      exact countOutsideBuffer s j
    rw [equal, mem]
    simpa [Crypto.HMACSHA256.ARM64.writeWords] using
      Crypto.HMACSHA256.ARM64.writeWords_word s.mem (contextCount s) (fun _ => 32#64)
        1 0 (by decide) (by decide)
  · intro i part
    change copied.mem.read8 (contextBuffer s + BitVec.ofNat 64 i) = _
    rw [← buf, copy.copied i part, start, mem]
    exact read8_of_cell _ (write64_cells_outside _ _ _ _ (ready.countDisjoint i part))
  · intro p count extent
    change copied.mem.cells p = _
    have saved := copy.outside p (by rw [buf]; exact extent)
    rw [saved, mem]
    exact write64_cells_outside _ _ _ _ count
  · exact (copy.regs 8#5 (by decide) (by decide) (by decide) (by decide)).trans setup.context
  · exact (copy.regs 2#5 (by decide) (by decide) (by decide) (by decide)).trans setup.stack

attribute [local irreducible] runSeedCopy seedUpdateBeforeCopy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem seedUpdateData_effect (s : CPU) (ready : SeedUpdateInput s) :
    SeedUpdateData s (seedUpdateExit s) := by
  let before := seedUpdateBeforeCopy s
  let copied := runSeedCopy before 32
  have setup := seedUpdateBeforeCopy_result s ready.noBytes ready.length
  have start : before.reg 9#5 = seedUpdateInput s := setup.src
  have buf : before.reg 7#5 = contextBuffer s := setup.dst
  have copy := runSeedCopy_result before setup.count (by intro i hi; rw [start, buf]; exact ready.copyDisjoint i hi)
    32 (by decide)
  have out : seedUpdateExit s = copied.advance 20 := seedCopyGuard_out copied copy.count
  rw [out]
  exact seedUpdateData_transport s before copied ready setup copy

end Crypto.SHA512Block.RISCV64
