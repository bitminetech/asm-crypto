import Proofs.BlsFpSub.RISCVStandardEntry
import Proofs.BlsFpSub.RISCVStandardPath
import Proofs.RISCV64.Generated.SailBlsFpSubStandardDecode

namespace Crypto.BlsFpSub.RISCV64.Standard

open Crypto.RISCV64 (CPU Reg)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants sized_phase_public)
open Crypto.AES128CTR.RISCV64 (DataGrants observations runDecoded)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem checked_image :
    Crypto.P256.ModAdd.RISCV64.Linked.checkFragment
      Crypto.BlsFpSub.StandardImage.riscvInstructions 0 fullCode = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem sail_image :
    Crypto.P256.ModAdd.RISCV64.Linked.CheckedSailImage
      Crypto.BlsFpSub.StandardImage.riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply Crypto.RISCV64.SailPort.blsfpsubstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj Crypto.RISCV64.SailPort.blsfpsubstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

private theorem prefix_checked : sizedPhaseChecked 48 [] [] entryMoves = true := by decide +kernel

structure EntryPublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  left : s.reg 10#5 = t.reg 10#5
  right : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5

theorem entry_public {s t : CPU} (same : EntryPublic s t) :
    observations fullCode s = observations fullCode t := by
  obtain ⟨ds, leftS, bs, ls, ss, _, ps⟩ := prefix_effect s
  obtain ⟨dt, leftT, bt, lt, st, _, pt⟩ := prefix_effect t
  have front := sized_phase_public prefix_checked (by decide +kernel) same.pc (by
    intro r member
    change r ∈ ([] : List Reg) at member
    contradiction)
  have body : observations code (runDecoded entryMoves s) = observations code (runDecoded entryMoves t) := by
    apply public_trace
    exact ⟨by rw [ps, pt, same.pc], by rw [leftS, leftT, same.left],
      by rw [bs, bt, same.right], by rw [ds, dt, same.output],
      by rw [ls, lt, same.link], by rw [ss, st, same.stack]⟩
  unfold fullCode
  simp only [Crypto.AES128CTR.RISCV64.observations_append]
  exact congrArg₂ List.append front body

structure EntryGrants (s : CPU) : Prop where
  left : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Crypto.RISCV64.Access.read (s.reg 10#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  right : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Crypto.RISCV64.Access.read (s.reg 11#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  pool : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Crypto.RISCV64.Access.read (s.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset + BitVec.ofNat 64 off) .double).permitted s.mem = true
  result : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Crypto.RISCV64.Access.write (s.reg 12#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true

theorem core_grants {s : CPU} (g : EntryGrants s) : CallGrants (runDecoded entryMoves s) := by
  obtain ⟨dst, a, b, _, _, mem, pc⟩ := prefix_effect s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off aligned fits
    rw [a, mem]
    exact g.left off aligned fits
  · intro off aligned fits
    rw [b, mem]
    exact g.right off aligned fits
  · intro off aligned fits
    rw [mem, pc]
    simpa [constantAddr, riscvModulusOffset, Crypto.BlsFpSub.StandardImage.riscvModulusOffset,
      BitVec.add_assoc] using g.pool off aligned fits
  · intro off aligned fits
    rw [dst, mem]
    exact g.result off aligned fits

theorem entry_grants {s : CPU} (grants : EntryGrants s) :
    DataGrants fullCode s := by
  have frontGrant : DataGrants entryMoves s :=
    sized_phase_grants (⟨by simp, by simp⟩ : SizedWindows 48 [] [] s) prefix_checked
  unfold fullCode
  rw [Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨frontGrant, call_grants (core_grants grants)⟩

#print axioms entry_grants
#print axioms entry_public
end Crypto.BlsFpSub.RISCV64.Standard
