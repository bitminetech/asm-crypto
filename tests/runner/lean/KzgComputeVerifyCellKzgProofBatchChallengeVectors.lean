import Reference.KzgComputeVerifyCellKzgProofBatchChallenge
import Reference.KzgFrSub

open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (toBE toLE)
open EthLib.Cryptography.Kzg (Cell Bytes48)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)

private def cell (seed : Nat) (bad : Option Nat := none) : Cell :=
  (Vector.ofFn (n := 64) fun i => toBE 32
    (if bad == some i.val then modulus else (seed + i.val^5) % modulus)).flatten

private def casesForChallenge : Array Request :=
  let inf := G1_POINT_AT_INFINITY
  let g : Bytes48 := toBE 48
    0x97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
  let invalid := toBE 48 0
  let a := cell 0
  let b := cell (modulus - 1)
  let q : Request := ⟨#[inf,g], #[1,0], #[0,127], #[a,b], #[g,inf]⟩
  #[⟨#[],#[],#[],#[],#[]⟩, ⟨#[g],#[],#[],#[],#[]⟩,
    ⟨#[inf],#[0],#[12],#[b],#[inf]⟩, q,
    {q with commitmentIndices := #[1,1], cellIndices := #[127,127]},
    {q with cellIndices := #[0]}, {q with cells := #[a]}, {q with proofs := #[inf]},
    {q with commitments := #[inf,invalid]}, {q with commitmentIndices := #[0,2]},
    {q with cellIndices := #[1,128]}, {q with proofs := #[g,invalid]},
    {q with cells := #[cell 7 (some 0),b]}, {q with cells := #[a,cell 1 (some 63)]},
    {q with commitments := #[invalid], proofs := #[]},
    {q with commitments := #[invalid], commitmentIndices := #[2,0]},
    {q with commitmentIndices := #[0,0xffffffffffffffff], cellIndices := #[128,0]},
    {q with cellIndices := #[0xffffffffffffffff,0], proofs := #[invalid,g]},
    {q with proofs := #[invalid,g], cells := #[cell 1 (some 31),b]},
    {q with commitments := #[]}]

private def word (n : Nat) : ByteArray := ⟨(toLE 8 n).toArray⟩

private def packList {α : Type} (xs : Array α) (f : α → ByteArray) : ByteArray :=
  xs.foldl (fun acc x => acc ++ f x) (word xs.size)

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected packed vector path")
  let mut data := ByteArray.empty
  for q in casesForChallenge do
    let inputs := packList q.commitments (fun b => ⟨b.toArray⟩) ++
      packList q.commitmentIndices (fun n => word n.toNat) ++
      packList q.cellIndices (fun n => word n.toNat) ++
      packList q.cells (fun b => ⟨b.toArray⟩) ++ packList q.proofs (fun b => ⟨b.toArray⟩)
    for capacity in [8, required q - 1, required q, required q + 7] do
      let (status, result) := reference capacity q
      data := data ++ word capacity ++ word status.toNat ++ inputs
      if let some bytes := result then data := data ++ ByteArray.mk bytes.toArray
  IO.FS.writeBinFile path data
