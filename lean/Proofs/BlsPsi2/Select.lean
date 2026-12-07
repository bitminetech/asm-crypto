import Init.Data.BitVec.Lemmas

namespace Crypto.BlsPsi2

abbrev Word := BitVec 64

/-- The native mask is all ones for a finite point and all zeroes at infinity. -/
def finiteMask (finite : Bool) : Word := if finite then BitVec.allOnes 64 else 0

def selectWord (original result mask : Word) : Word :=
  original ^^^ ((original ^^^ result) &&& mask)

theorem select_word (original result : Word) (finite : Bool) :
    selectWord original result (finiteMask finite) = if finite then result else original  := by
  cases finite
  · simp [selectWord, finiteMask]
  · change original ^^^ ((original ^^^ result) &&& BitVec.allOnes 64) = result
    rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem mask_word (word : Word) (finite : Bool) :
    word &&& finiteMask finite = if finite then word else 0  := by
  cases finite
  · exact BitVec.and_zero
  · exact BitVec.and_allOnes

/-- The OR reduction uses the full width of both Montgomery limbs. -/
def orWords (words : List Word) : Word := words.foldl (· ||| ·) 0

theorem word_or_zero (a b : Word) : a ||| b = 0 ↔ a = 0 ∧ b = 0  := by
  exact BitVec.or_eq_zero_iff

private theorem or_words_aux (words : List Word) (carry : Word) :
    words.foldl (· ||| ·) carry = 0 ↔ carry = 0 ∧ ∀ w ∈ words, w = 0  := by
  induction words generalizing carry with
  | nil => simp
  | cons a tail ih =>
    rw [List.foldl_cons,ih,word_or_zero]
    constructor
    · rintro ⟨⟨hc,ha⟩,hs⟩
      refine ⟨hc,?_⟩
      intro w h
      rcases List.mem_cons.mp h with eq|within
      · exact eq.trans ha
      · exact hs _ within
    · rintro ⟨hc,hs⟩
      exact ⟨⟨hc,hs a (by simp)⟩,fun w h => hs w (List.mem_cons_of_mem _ h)⟩

theorem or_words_zero (words : List Word) : orWords words = 0 ↔ ∀ w ∈ words, w = 0  := by
  change words.foldl (· ||| ·) (0 : Word) = 0 ↔ ∀ w ∈ words, w = 0
  rw [or_words_aux]
  simp

end Crypto.BlsPsi2
