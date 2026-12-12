import Proofs.KzgBitReversal.EthLib

open Crypto.KzgBitReversal

example : List.ofFn (reference (bits := 1) (fun i => i.val)) = [0, 1] := by decide +kernel

example : List.ofFn (reference (bits := 3) (fun i => i.val)) = [0, 4, 2, 6, 1, 5, 3, 7] := by
  decide +kernel

example : List.ofFn (reference (bits := 4) (fun i => i.val)) =
    [0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15] := by
  decide +kernel

example : reference (bits := 6) (fun i => i.val) ⟨1, by decide⟩ = 32 := by decide +kernel

open EthLib.Cryptography.Kzg.BitReversal in
example : bitReversalPermutation (Array.ofFn fun i : Index 3 => i.val) = #[0, 4, 2, 6, 1, 5, 3, 7] := by
  rw [← reference_eq_ethlib]
  decide +kernel
