import Proofs.BlsFp2Inverse.X86Stable
import Proofs.BlsFpMul.X86Access

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.BlsFpMul.X86_64 (DataPermitted savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)

theorem region_access {a : Authority} (r : Region) (valid : r.Valid) (write : Bool)
    (allowed : ∀ p, r.Contains p → canonical p = true ∧
      (if write then a.writable p else a.readable p))
    (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨write, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, room, rfl⟩
  change j < width at room
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact allowed _ (caller_region_contains_offset _ valid _ (by omega))

theorem multiply_frame {base : Val} {c : Invocation base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) :
    Crypto.BlsFpMul.X86_64.stackRegion s = regionSlice (frame c.cpu) 944 64 := by
  unfold Crypto.BlsFpMul.X86_64.stackRegion savedBase frame
  rw [stackRegion_slice _ _ _ _ (by decide), sp, BitVec.sub_sub]
  rfl

theorem multiply_frame_inside {base : Val} {c : Invocation base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) (p : Val)
    (within : (Crypto.BlsFpMul.X86_64.stackRegion s).Contains p) :
    (nestedFrame c.cpu).Contains p := by
  rw [multiply_frame sp] at within
  have equal : regionSlice (frame c.cpu) 944 64 = regionSlice (nestedFrame c.cpu) 944 64 := by
    change (⟨(frame c.cpu).base + 944#64, 64⟩ : Region) =
      ⟨(frame c.cpu).base + 0#64 + 944#64, 64⟩
    rw [BitVec.add_zero]
  rw [equal] at within
  exact regionSlice_inside _ _ _ (nestedFrame_valid c) (by change 944 + 64 ≤ 1008; decide) p within

theorem multiply_frame_valid {base : Val} {c : Invocation base} {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 160#64) :
    (Crypto.BlsFpMul.X86_64.stackRegion s).Valid := by
  rw [multiply_frame sp]
  exact regionSlice_valid _ _ _ (frame_valid c) (by change 944 + 64 ≤ 1160; decide)

theorem pool_offset (base : Val) (off : Nat) (lower : Crypto.BlsFpMul.x86ModulusOffset ≤ off) :
    codeBase base .multiply + BitVec.ofNat 64 off =
      (pool base).base + BitVec.ofNat 64 (off - Crypto.BlsFpMul.x86ModulusOffset) := by
  rw [pool_base]
  unfold Crypto.BlsFpMul.X86_64.modulusAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Nat.add_sub_of_le lower]

end Crypto.BlsFp2Inverse.X86_64
