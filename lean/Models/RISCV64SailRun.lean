import Models.RISCV64SailDecodeProof
import Models.RISCV64SailFetch
import Models.RISCV64SailStep

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

noncomputable def decodeFetched (m : Machine) : FetchResult → Option (Nat × DecodeResult)
  | .F_RVC low => some (2, (encdec_compressed_backwards low).run m)
  | .F_Base full => some (4, (encdec_backwards full).run m)
  | _ => none

/-- A successful image certificate determines the result of decoding the
fetched memory bytes, for both instruction lengths. -/
theorem decodeFetched_of_image {m : Machine} {memory : Memory} {pc : Addr}
    {read : Nat → BitVec 8} {off limit n : Nat} {ast : instruction}
    (lo : memory.read16 pc = (read (off + 1)).append (read off))
    (full : memory.read32 pc = littleWord read off)
    (h : decodeResult m read off limit = some (n, .ok ast m)) :
    decodeFetched m (instructionBits memory pc) = some (n, .ok ast m) := by
  change memory.read16 pc = (read (off + 1) ++ read off) at lo
  have tag : isRVC (read (off + 1) ++ read off) =
      !((read (off + 1) ++ read off).setWidth 2 == 3#2) := rfl
  by_cases fits : off % 2 = 0 ∧ off + 2 ≤ limit
  · by_cases long : (read (off + 1) ++ read off).setWidth 2 = 3#2
    · by_cases fitsWord : off + 4 ≤ limit
      · simpa [decodeResult, fits, long, fitsWord, instructionBits, lo, full, tag, decodeFetched] using h
      · simp [decodeResult, fits, long, fitsWord] at h
    · simpa [decodeResult, fits, long, instructionBits, lo, tag, decodeFetched] using h
  · simp [decodeResult, fits] at h

/-- A successful full Sail fetch, decode and retirement of the same instruction. -/
theorem stepScalar_of_fetch {m out : Machine} {bits : FetchResult} {bytes : Nat} {ast : instruction}
    (fetched : (fetch ()).run m = .ok bits m)
    (decode : decodeFetched m bits = some (bytes, .ok ast m))
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (retired : (retireScalar bytes ast).run m = .ok true out) :
    stepScalar.run m = .ok (some ast) out := by
  cases bits with
  | F_RVC low =>
    simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq] at decode
    obtain ⟨rfl, dec⟩ := decode
    simp [stepScalar, run_map, fetched, enabled, ext_decode_compressed, dec, retired]
  | F_Base full =>
    simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq] at decode
    obtain ⟨rfl, dec⟩ := decode
    simp [stepScalar, run_map, fetched, ext_decode, dec, retired]
  | F_Error | F_Ext_Error => cases decode

end Crypto.RISCV64.SailPort
