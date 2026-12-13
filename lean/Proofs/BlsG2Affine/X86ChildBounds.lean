import Proofs.BlsG2Affine.X86Context
import Proofs.BlsFp2Inverse.X86Memory
import Proofs.BlsFp6Mul.X86Operands

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def childFrame (s : Cpu) (bytes : Nat) : Region :=
  regionSlice (frame s) (1160 - bytes) bytes

theorem child_frame_at {origin s : Cpu} {site : Site} {off : Nat}
    (entry : Entered origin s site off) {n : Nat} (fit : n ≤ 1160) :
    (⟨s.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = childFrame origin n := by
  have identity (sp : Val) : sp - 344#64 - 8#64 - BitVec.ofNat 64 n =
      sp - 1512#64 + BitVec.ofNat 64 (1160 - n) := by
    have shape : 1512#64 = 344#64 + 8#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 (1160 - n) := by
      change BitVec.ofNat 64 1512 = BitVec.ofNat 64 344 + BitVec.ofNat 64 8 +
        BitVec.ofNat 64 n + BitVec.ofNat 64 (1160 - n)
      simp only [← BitVec.ofNat_add]
      have h : 344 + 8 + n + (1160 - n) = 1512 := by omega
      rw [h]
    rw [shape]
    simp only [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [entry.sp]
  exact congrArg (fun p => Region.mk p n) (identity (origin.regs.get .rsp))

theorem child_frame_valid {base : Val} (c : Invocation base) {n : Nat} (fits : n ≤ 1160) :
    (childFrame c.cpu n).Valid := by
  apply regionSlice_valid _ _ _ (frame_valid c)
  change 1160 - n + n ≤ 1512
  omega

theorem child_frame_inside {base : Val} (c : Invocation base) {n : Nat} (fit : n ≤ 1160)
    (p : Val) (held : (childFrame c.cpu n).Contains p) : (layout c.cpu).child.Contains p := by
  rw [child_slice]
  have sub : childFrame c.cpu n = regionSlice (regionSlice (frame c.cpu) 0 1168) (1160 - n) n := by
    simp [childFrame, regionSlice]
  rw [sub] at held
  exact regionSlice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1512; decide))
    (by change 1160 - n + n ≤ 1168; omega) _ held

theorem child_frame_separate {base : Val} (c : Invocation base) {site : Site} {off : Nat}
    {s : Cpu} (entry : Entered c.cpu s site off) {n : Nat} (fits : n ≤ 1160) :
    (childFrame c.cpu n).Disjoint (⟨s.regs.get .rsp, 8⟩ : Region) := by
  unfold childFrame
  rw [link_slice entry]
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by omega)
    (by change 1160 + 8 ≤ 1512; decide)

theorem continuation_canonical {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) (member : (site, off) ∈ stages) :
    canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
  rw [entry.continuation]
  have valid := c.canonicalLink (site, off) member
  change canonical (resume off base) = true at valid
  exact (congrArg (resume off) c.pc).symm ▸ valid

theorem operand_aligned {base : Val} (c : Invocation base) (op : Operand) :
    (op.address (layout c.cpu)).toNat % 8 = 0 := by
  have work : (layout c.cpu).workBase.toNat % 8 = 0 := by
    have available := c.stackAvailable
    change 1512 ≤ _ at available
    have endFrame := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 344 (by omega)
    have valid := c.stackAligned
    change (c.cpu.regs.get .rsp - 344#64).toNat % 8 = 0
    omega
  have aligned : ((layout c.cpu).region op.buffer).base.toNat % 8 = 0 := by
    cases op.buffer
    · exact c.inputAligned
    · exact work
    · exact c.outputAligned
  have offset : op.offset % 8 = 0 := by cases op <;> rename_i i <;> fin_cases i <;> decide
  rw [Operand.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, aligned, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), offset]

theorem nested_stack_aligned {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [entry.sp, show (layout c.cpu).workBase = c.cpu.regs.get .rsp - 344#64 from rfl, BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 352#64).toNat % 16 = 8
  have enough := c.stackAvailable
  change 1512 ≤ _ at enough
  have endFrame := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 352 (by omega)
  have aligned := c.stackAligned
  omega

open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

end Crypto.BlsG2Affine.X86_64
