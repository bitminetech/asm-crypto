import Reference.SHA512Block
import Mathlib.Tactic.IntervalCases

namespace Crypto.SHA512Block

open Crypto.Reference.SHA512Block (Block seedBlock)
open EthLib.Base.ByteOrder (ofBE)

/-- The buffer content passed to compression by the fixed-length finalization. -/
def paddedSeed (seed : Vector UInt8 32) : Vector UInt8 128 :=
  Vector.ofFn fun i =>
    if i.val < 32 then seed[i.val]!
    else if i.val = 32 then 0x80
    else if i.val = 126 then 1
    else 0

def blockFromBytes (bytes : Vector UInt8 128) : Block :=
  Vector.ofFn fun i =>
    BitVec.ofNat 64 (ofBE ((List.range 8).map (fun j => bytes[8 * i.val + j]!)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem seedBlock_bytes (seed : Vector UInt8 32) :
    blockFromBytes (paddedSeed seed) = seedBlock seed := by
  apply Vector.ext
  intro i hi
  simp only [blockFromBytes, seedBlock, Vector.getElem_ofFn]
  have byte_eq (j : Nat) (jFit : j < 8) :
      (paddedSeed seed)[8 * i + j]! =
        (if 8 * i + j < 32 then seed[8 * i + j]! else
          if 8 * i + j = 32 then 0x80 else if 8 * i + j = 126 then 1 else 0) := by
    rw [getElem!_pos _ _ (by omega)]
    simp only [paddedSeed, Vector.getElem_ofFn]
  by_cases data : i < 4
  · rw [if_pos data]
    congr 2
    apply List.map_congr_left
    intro j hj
    rw [byte_eq j (List.mem_range.mp hj), if_pos (by have := List.mem_range.mp hj; omega)]
  · have range : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
    simp only [if_neg data, range, List.map_cons, List.map_nil,
      byte_eq 0 (by decide), byte_eq 1 (by decide), byte_eq 2 (by decide), byte_eq 3 (by decide),
      byte_eq 4 (by decide), byte_eq 5 (by decide), byte_eq 6 (by decide), byte_eq 7 (by decide)]
    interval_cases i
    all_goals
      simp (config := {decide := true}) only [↓reduceIte]

end Crypto.SHA512Block
