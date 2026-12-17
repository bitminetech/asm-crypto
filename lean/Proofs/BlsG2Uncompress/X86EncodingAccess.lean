import Proofs.BlsG2Uncompress.X86EncodingPair
import Proofs.BlsG1Uncompress.X86CallerCopyGrants

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure EncodingArea (r : Authority) (s : Cpu) : Prop where
  source : (copyRegion (s.regs.get .rbx) 12).Valid
  dest : (copyRegion (maskedArea s) 12).Valid
  apart : (copyRegion (s.regs.get .rbx) 12).Disjoint (copyRegion (maskedArea s) 12)
  read : ∀ p, (copyRegion (s.regs.get .rbx) 12).Contains p → X86.canonical p = true ∧ r.readable p
  write : ∀ p, (copyRegion (maskedArea s) 12).Contains p → X86.canonical p = true ∧ r.writable p
  mask : r.readable (maskedArea s)

theorem EncodingArea.access (c : EncodingArea ra s) (live : s.ms = none) : EncodingAccess ra s := by
  have copied := copy_encoding s live c.source c.dest c.apart
  refine ⟨c.source, c.dest, c.apart, ?_, ?_⟩
  · apply copy_region_grants (encoding_observations s live) _ (checked_supported (input_checked false))
      c.source c.dest c.read c.write
    intro e hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> rfl
  · apply grants_from_events
    · intro event seen access present p byte
      rw [clear_flags_observations] at seen
      obtain rfl := List.mem_singleton.mp seen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      have area : maskedArea (afterEncoding s) = maskedArea s := by
        rw [maskedArea, afterEncoding, copied.stack]; rfl
      have atStart : (copyRegion (maskedArea s) 12).Contains (maskedArea s) := by
        simpa only [BitVec.add_zero] using caller_region_contains_offset _ c.dest 0 (by change 0 < 96; decide)
      rcases present with rfl | rfl
      all_goals
        obtain ⟨j, h, rfl⟩ := byte
        change j < 1 at h
        have eq : j = 0 := by omega
        subst j
        dsimp only
        rw [area, BitVec.add_zero]
      · exact ⟨(c.write _ atStart).1, c.mask⟩
      · exact c.write _ atStart
    · exact checked_supported (mask_checked false)

theorem EncodingArea.transfer {off : Nat} (c : EncodingArea ra s) (h : HeaderState fast base off s t) :
    EncodingArea ra t := by
  constructor <;> simp only [maskedArea, h.registers]
  · exact c.source
  · exact c.dest
  · exact c.apart
  · exact c.read
  · exact c.write
  · exact c.mask

#print axioms EncodingArea.access
#print axioms EncodingArea.transfer

end Crypto.BlsG2Uncompress.X86_64
