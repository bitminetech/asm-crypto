import Proofs.KzgBlobToPoly.X86Wrapper

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul.X86_64 (constantWord correctionConstants)

theorem read_word_same {m n : Mem} {r : Region} (valid : r.Valid)
    {off : Nat} (size : off + 8 ≤ r.bytes)
    (frame : ∀ p, r.Contains p → m.read p = n.read p) :
    m.readSize .q (r.base + BitVec.ofNat 64 off) = n.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j hj
  apply frame
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by omega)

theorem read_limbs_same {m n : Mem} {r : Region} (valid : r.Valid) (size : 32 ≤ r.bytes)
    (frame : ∀ p, r.Contains p → m.read p = n.read p) :
    readLimbs m r.base = readLimbs n r.base := by
  have word (j : Nat) (fits : j + 8 ≤ 32) := read_word_same valid (fits.trans size) frame
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  simp only [← byteView_read64, low, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

theorem Invocation.fixed_unwritable {base : Val} (c : Invocation base) (r : Region)
    (tag : r ∈ fixedRegions base c.cpu) (p : Val) (held : r.Contains p) : ¬c.authority.writable p := by
  intro writes
  rcases c.permissions.write p writes with stack | output
  · exact c.stackFixed r tag p ⟨stack, held⟩
  · exact c.outputFixed r tag p ⟨output, held⟩

theorem ParserResources.advance {base : Val} {c : Invocation base} {s out : Cpu}
    {events : List Event} (res : ParserResources c s) (ran : LinkedReplay (family base) c.authority s events out) :
    ParserResources c out := by
  have radix : Child.radixRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have pool : Child.constantsRegion (parserBase base) ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have const (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord out (Child.multiplyBase (parserBase base)) off =
      constantWord s (Child.multiplyBase (parserBase base)) off := by
    unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact read_word_same (c.fixedValid _ pool) fits (fun p held => ran.keeps_unwritable p
      (c.fixed_unwritable _ pool p held))
  refine ⟨fun tag => ran.keeps_code (c.code tag) (res.loaded tag), ?_, ?_, ?_⟩
  · rw [read_limbs_same (c.fixedValid _ radix) (by change 32 ≤ 32; decide)
      (fun p held => ran.keeps_unwritable p (c.fixed_unwritable _ radix p held))]
    exact res.radix
  · unfold correctionConstants
    rw [const 0 (by decide), const 8 (by decide), const 16 (by decide), const 24 (by decide)]
    exact res.modulus
  · exact (const 32 (by decide)).trans res.inverse

end Crypto.Kzg.BlobToPoly.X86_64
