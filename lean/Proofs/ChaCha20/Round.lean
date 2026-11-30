import Reference.ChaCha20

namespace Crypto.ChaCha20

open EthLib.Base (rotl32)
open EthLib.Cryptography.ChaCha20Poly1305 (State quarterRound quarterRoundState doubleRound)

abbrev Slot := Fin 16

inductive Rotation where
  | by16 | by12 | by8 | by7
  deriving DecidableEq

def Rotation.left : Rotation → UInt32
  | .by16 => 16
  | .by12 => 12
  | .by8 => 8
  | .by7 => 7

/-- The word operations common to the scalar implementations and each SIMD lane. -/
inductive WordInstruction where
  | add (destination source : Slot)
  | xor (destination source : Slot)
  | rotate (destination : Slot) (count : Rotation)
  deriving DecidableEq

def WordInstruction.step (s : State) : WordInstruction → State
  | .add dst src => s.set dst (s[dst] + s[src])
  | .xor dst src => s.set dst (s[dst] ^^^ s[src])
  | .rotate dst count => s.set dst (rotl32 s[dst] count.left)

def quarterCode (a b c d : Slot) : List WordInstruction :=
  [.add a b, .xor d a, .rotate d .by16,
   .add c d, .xor b c, .rotate b .by12,
   .add a b, .xor d a, .rotate d .by8,
   .add c d, .xor b c, .rotate b .by7]

structure DistinctSlots (a b c d : Slot) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

set_option maxRecDepth 4096 in
theorem quarter_code (s : State) (a b c d : Slot) (distinct : DistinctSlots a b c d) :
    (quarterCode a b c d).foldl WordInstruction.step s = quarterRoundState s a b c d := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := distinct
  have same (i j : Slot) : i ≠ j → i.val ≠ j.val := fun h e => h (Fin.ext e)
  apply Vector.ext
  intro i within
  simp only [quarterCode, List.foldl_cons, List.foldl_nil, WordInstruction.step,
    quarterRoundState, quarterRound, Vector.getElem_set, Rotation.left]
  simp [same _ _ ab, same _ _ ac, same _ _ ad, same _ _ bc, same _ _ bd, same _ _ cd,
    same _ _ ab.symm, same _ _ ac.symm, same _ _ ad.symm, same _ _ bc.symm,
    same _ _ bd.symm, same _ _ cd.symm]
  have hab := same _ _ ab
  have hac := same _ _ ac
  have had := same _ _ ad
  have hbc := same _ _ bc
  have hbd := same _ _ bd
  have hcd := same _ _ cd
  by_cases ha : a.val = i <;> by_cases hb : b.val = i <;>
    by_cases hc : c.val = i <;> by_cases hd : d.val = i <;>
      first | omega | simp only [ha, hb, hc, hd, if_true, if_false]

def doubleCode : List WordInstruction :=
  quarterCode 0 4 8 12 ++ quarterCode 1 5 9 13 ++ quarterCode 2 6 10 14 ++ quarterCode 3 7 11 15 ++
  quarterCode 0 5 10 15 ++ quarterCode 1 6 11 12 ++ quarterCode 2 7 8 13 ++ quarterCode 3 4 9 14

theorem double_code (s : State) : doubleCode.foldl WordInstruction.step s = doubleRound s := by
  unfold doubleCode doubleRound
  simp only [List.foldl_append]
  rw [quarter_code _ 0 4 8 12 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 1 5 9 13 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 2 6 10 14 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 3 7 11 15 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 0 5 10 15 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 1 6 11 12 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 2 7 8 13 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    quarter_code _ 3 4 9 14 ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩]

end Crypto.ChaCha20
