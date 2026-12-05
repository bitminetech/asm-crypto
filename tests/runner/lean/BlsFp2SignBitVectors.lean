import Reference.BlsFp2SignBit

open EthLib.Base.ByteOrder (toLE)

-- Montgomery encodings with independently computed signs on either side of the half-modulus boundary.
private def below : Nat :=
  0x11ebab9dbb81e28c6cf28d7901622c038b256521ed1f9bcb57605e0db0ddbb51b93c0018d6c40005321300000006554f

private def above : Nat :=
  0x40ab3263eff0206ef148d1ea0f4c069eca8f3318332bb7a07e83a49a2e99d6932b7fff2ed47fffd43f5fffffffcaaae

private def answers : List (Nat × Nat × Nat) :=
  [(0, 0, 0), (below, 0, 0), (above, 0, 1), (0, below, 0), (0, above, 1),
   (above, below, 0), (below, above, 1), (above, above, 1)]

#guard answers.all (fun (low, high, expected) =>
  (Crypto.BlsFp2SignBit.reference (toLE 48 low) (toLE 48 high)).toNat == expected)
