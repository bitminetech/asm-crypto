import Proofs.BlsG2Mul.Memory

namespace Crypto.BlsG2Mul
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305 (Word)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

theorem point_of_words {m n : Arm64.Memory} {p q : Word}
    (same : ∀ i : Fin 36, m.read64 (p + BitVec.ofNat 64 (8*i.val)) =
      n.read64 (q + BitVec.ofNat 64 (8*i.val))) :
    pointValue m p = pointValue n q := by
  have h0 := same 0
  have h1 := same 1
  have h2 := same 2
  have h3 := same 3
  have h4 := same 4
  have h5 := same 5
  have h6 := same 6
  have h7 := same 7
  have h8 := same 8
  have h9 := same 9
  have h10 := same 10
  have h11 := same 11
  have h12 := same 12
  have h13 := same 13
  have h14 := same 14
  have h15 := same 15
  have h16 := same 16
  have h17 := same 17
  have h18 := same 18
  have h19 := same 19
  have h20 := same 20
  have h21 := same 21
  have h22 := same 22
  have h23 := same 23
  have h24 := same 24
  have h25 := same 25
  have h26 := same 26
  have h27 := same 27
  have h28 := same 28
  have h29 := same 29
  have h30 := same 30
  have h31 := same 31
  have h32 := same 32
  have h33 := same 33
  have h34 := same 34
  have h35 := same 35
  simp [BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35
  simp [pointValue,readFp2,readWords,BitVec.add_assoc,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35]

end Crypto.BlsG2Mul
