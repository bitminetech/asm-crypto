import Proofs.BlsG1InSubgroup.X86FieldPhase

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView_read64)

set_option maxRecDepth 16000

theorem Invocation.image_after {base : Val} {adx : Bool} (c : Invocation adx base)
    {t : Cpu} {events : List Event} (path : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events t)
    (image : LinkedImage) :
    Crypto.X86_64.FieldReplay.loaded ((linkedFamily adx base).bytes image) ((linkedFamily adx base).address image) t :=
  path.keeps_code (c.code_rights image) (c.loaded image)

theorem Invocation.literal_unchanged {base : Val} {adx : Bool} (c : Invocation adx base)
    {s t : Cpu} {events : List Event} (path : LinkedReplay (linkedFamily adx base) c.clipped s events t)
    (p : Val) (inside : literalAt adx base p) : t.mem.read p = s.mem.read p :=
  path.keeps_unwritable p (fun h => c.immutable _ (.inr inside) h.2)

theorem Invocation.literal_word {base : Val} {adx : Bool} (c : Invocation adx base)
    {s t : Cpu} {events : List Event} (path : LinkedReplay (linkedFamily adx base) c.clipped s events t)
    {r : Region} (valid : r.Valid) (pool : ∀ p, r.Contains p → literalAt adx base p)
    (i : Nat) (fits : i + 8 ≤ r.bytes) :
    t.mem.readSize .q (r.base + BitVec.ofNat 64 i) = s.mem.readSize .q (r.base + BitVec.ofNat 64 i) :=
  read_word_of_frame (before := s.mem) (after := t.mem) valid (fun p h => by simp only [byteView, Arm64.Memory.ofFn]; rw [c.literal_unchanged path p (pool p h)]) i fits

theorem Invocation.literal_words {base : Val} {adx : Bool} (c : Invocation adx base)
    {s t : Cpu} {events : List Event} (path : LinkedReplay (linkedFamily adx base) c.clipped s events t)
    {r : Region} (valid : r.Valid) (pool : ∀ p, r.Contains p → literalAt adx base p)
    (size : 48 ≤ r.bytes) :
    readWords (byteView t.mem) r.base = readWords (byteView s.mem) r.base := by
  have keep (i : Nat) (fits : i + 8 ≤ 48) := c.literal_word path valid pool i (by omega)
  have zero := keep 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [readWords, ← byteView_read64]
  change Crypto.BlsFpNeg.Words.mk (t.mem.readSize .q r.base)
    (t.mem.readSize .q (r.base + 8#64))
    (t.mem.readSize .q (r.base + 16#64))
    (t.mem.readSize .q (r.base + 24#64))
    (t.mem.readSize .q (r.base + 32#64))
    (t.mem.readSize .q (r.base + 40#64)) =
    Crypto.BlsFpNeg.Words.mk (s.mem.readSize .q r.base)
    (s.mem.readSize .q (r.base + 8#64))
    (s.mem.readSize .q (r.base + 16#64))
    (s.mem.readSize .q (r.base + 24#64))
    (s.mem.readSize .q (r.base + 32#64))
    (s.mem.readSize .q (r.base + 40#64))
  rw [zero, keep 8 (by decide), keep 16 (by decide), keep 24 (by decide), keep 32 (by decide), keep 40 (by decide)]

namespace StandardScalar

theorem ImageFacts.preserved {base : Val} (c : Invocation false base) {s t : Cpu}
    {events : List Event} (path : LinkedReplay (linkedFamily false base) c.clipped s events t)
    (image : ImageFacts base s) : ImageFacts base t := by
  have double := image.doublePoolValid
  have add := image.addPoolValid
  have one := image.oneValid
  have dPool := fun op p h => show literalAt false base p from
    .inr (.inr (.inr (.inr (.inl ⟨op,h⟩))))
  have aPool := fun op p h => show literalAt false base p from
    .inr (.inr (.inr (.inr (.inr (.inl ⟨op,h⟩)))))
  have oPool := fun p h => show literalAt false base p from
    .inr (.inr (.inr (.inr (.inr (.inr h)))))
  refine { image with doubleModulus := ?_, addModulus := ?_, doubleInverse := ?_, addInverse := ?_, one := ?_ }
  · intro op
    rw [c.literal_words path (double op) (dPool op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))]
    exact image.doubleModulus op
  · intro op
    rw [c.literal_words path (add op) (aPool op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))]
    exact image.addModulus op
  · rw [c.literal_word path (double .mul) (dPool .mul) 48 (by change 56 ≤ 56; decide)]
    exact image.doubleInverse
  · rw [c.literal_word path (add .mul) (aPool .mul) 48 (by change 56 ≤ 56; decide)]
    exact image.addInverse
  · rw [c.literal_words path one oPool (by change 48 ≤ 48; decide)]
    exact image.one

#print axioms ImageFacts.preserved

end StandardScalar

namespace ADXScalar

theorem ImageFacts.preserved {base : Val} (c : Invocation true base) {s t : Cpu}
    {events : List Event} (path : LinkedReplay (linkedFamily true base) c.clipped s events t)
    (image : ImageFacts base s) : ImageFacts base t := by
  have double := image.doublePoolValid
  have add := image.addPoolValid
  have one := image.oneValid
  have dPool := fun op p h => show literalAt true base p from
    .inr (.inr (.inr (.inr (.inl ⟨op,h⟩))))
  have aPool := fun op p h => show literalAt true base p from
    .inr (.inr (.inr (.inr (.inr (.inl ⟨op,h⟩)))))
  have oPool := fun p h => show literalAt true base p from
    .inr (.inr (.inr (.inr (.inr (.inr h)))))
  refine { image with doubleModulus := ?_, addModulus := ?_, doubleInverse := ?_, addInverse := ?_, one := ?_ }
  · intro op
    rw [c.literal_words path (double op) (dPool op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))]
    exact image.doubleModulus op
  · intro op
    rw [c.literal_words path (add op) (aPool op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56))]
    exact image.addModulus op
  · rw [c.literal_word path (double .mul) (dPool .mul) 48 (by change 56 ≤ 56; decide)]
    exact image.doubleInverse
  · rw [c.literal_word path (add .mul) (aPool .mul) 48 (by change 56 ≤ 56; decide)]
    exact image.addInverse
  · rw [c.literal_words path one oPool (by change 48 ≤ 48; decide)]
    exact image.one

#print axioms ImageFacts.preserved

end ADXScalar

end Crypto.BlsG1InSubgroup.X86_64
