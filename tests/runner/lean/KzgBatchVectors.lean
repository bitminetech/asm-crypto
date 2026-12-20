import Reference.KzgVerifyBlobKzgProofBatch
import Reference.KzgVerifyCellKzgProofBatch
import Reference.KzgRecoverCellsAndKzgProofs
import Reference.BlsFp6MulEthLib

open Crypto.Kzg
open Crypto.Kzg.BatchResult (required)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Base.ByteOrder (toLE toBE)
open EthLib.Cryptography.Kzg (Blob Bytes48 Cell TrustedSetup KZGProof)
open EthLib.Cryptography.Bls (G1 G2 Fp)

open EthLib.Cryptography.Kzg (rootsOfUnityBrp blsFieldToBytes)
open EthLib.Cryptography.Bls (Fr)

private def word (n : Nat) := ByteArray.mk (toLE 8 n).toArray

private def settings (setup : TrustedSetup) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for point in setup.g1LagrangeBrp.toArray ++ setup.g1Monomial.toArray do
    for x in [point.x, point.y, point.z] do
      out := out ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  for p in setup.g2Monomial.toArray do
    for v in [p.x, p.y, p.z] do
      for x in [v.c0, v.c1] do
        out := out ++ ByteArray.mk (toLE 48 (fromFp x)).toArray
  return out

private def pack {n : Nat} (xs : Array (Vector UInt8 n)) :=
  xs.foldl (fun out x => out ++ ByteArray.mk x.toArray)
    (word (24 + n * xs.size) ++ word 24 ++ word xs.size)

private def check {α : Type} (cap expected : Nat) (result : BitVec 64 × Option α)
    (payload : ByteArray) (encode : α → ByteArray) : IO ByteArray := do
  unless result.1.toNat == expected && result.2.isSome == (expected == 0) do
    throw (IO.userError s!"expected status {expected}, got {result.1.toNat}")
  let output := result.2.map encode |>.getD ByteArray.empty
  return word cap ++ word expected ++ payload ++ output

private def valid (b : Bool) := word (if b then 1 else 0)

private def blobs (setup : TrustedSetup) (bs : Array Blob) (cs ps : Array Bytes48) (cap status : Nat) : IO ByteArray :=
  check cap status (VerifyBlobKzgProofBatch.reference ⟨setup, bs, cs, ps, cap⟩)
    (pack bs ++ pack cs ++ pack ps) valid

private def cells (setup : TrustedSetup) (cs : Array Bytes48) (idx : List Nat) (xs : Array Cell) (ps : Array Bytes48)
    (cap status : Nat) : IO ByteArray :=
  let indices := idx.map (toLE 8)
  check cap status (VerifyCellKzgProofBatch.reference ⟨setup, cs, indices, xs, ps, cap⟩)
    (pack cs ++ pack indices.toArray ++ pack xs ++ pack ps) valid

private def recovered (result : Array Cell × Array KZGProof) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for x in result.1 do out := out ++ ByteArray.mk x.toArray
  for p in result.2 do out := out ++ ByteArray.mk p.bytes.toArray
  return out

private def recover (setup : TrustedSetup) (idx : List Nat) (xs : Array Cell) (cap status : Nat) : IO ByteArray :=
  let indices := idx.map (toLE 8)
  check cap status (RecoverCellsAndKzgProofs.reference ⟨setup, indices, xs, cap⟩)
    (pack indices.toArray ++ pack xs) recovered

-- A constant polynomial with value one in the field's big-endian wire format.
private def ones (n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun i => if i.val % 32 == 31 then 1 else 0

-- For p(X) = X every point proof is G1. For p(X) = X^64 each cell
-- is constant on its coset and the quotient by X^64 - h^64 is one.
private def linearBlob : Blob :=
  let xs := rootsOfUnityBrp 4096
  (Vector.ofFn fun (i : Fin 4096) => blsFieldToBytes (xs[i.val]?.getD Fr.zero)).flatten

private def linearCells : Array Cell :=
  let xs := rootsOfUnityBrp 8192
  Array.ofFn fun (i : Fin 128) =>
    (Vector.ofFn fun (j : Fin 64) =>
      blsFieldToBytes (xs[64 * i.val + j.val]?.getD Fr.zero)).flatten

private def degree64Cells : Array Cell :=
  (rootsOfUnityBrp 128).map fun x => (Vector.replicate 64 (blsFieldToBytes x)).flatten

private def cases (setup : TrustedSetup) (op : String) : IO (List ByteArray) := do
  let z : Blob := Vector.replicate _ 0
  let c : Cell := Vector.replicate _ 0
  let inf := G1.infinityBytes
  let g := G1.compress (G1.generator : G1 Fp)
  let bad := toBE 48 0
  let n := required 1
  match op with
  | "blob" =>
    let linear := G1.compress setup.g1Monomial[1]
    return [← blobs setup #[z] #[] #[] (n-1) 1,
            ← blobs setup #[z] #[] #[] n 15,
            ← blobs setup #[z] #[inf] #[] n 15,
            ← blobs setup #[z] #[bad] #[bad] n 13,
            ← blobs setup #[Vector.replicate _ 255] #[inf] #[bad] n 10,
            ← blobs setup #[z] #[inf] #[bad] n 14,
            ← blobs setup #[z,z] #[inf,bad] #[inf,bad] (required 2) 13,
            ← blobs setup #[z,z] #[inf,bad] #[bad,inf] (required 2) 14,
            ← blobs setup #[] #[] #[] (required 0) 0,
            ← blobs setup #[z] #[g] #[inf] n 0,
            ← blobs setup #[ones _] #[g] #[inf] n 0,
            ← blobs setup #[z,z] #[inf,inf] #[inf,inf] (required 2) 0,
            ← blobs setup #[linearBlob,ones _] #[linear,g] #[g,inf] (required 2) 0,
            ← blobs setup #[ones _,linearBlob] #[g,linear] #[inf,inf] (required 2) 0]
  | "cell" =>
    let linear := G1.compress setup.g1Monomial[1]
    let c64 := G1.compress setup.g1Monomial[64]
    let xs := degree64Cells
    return [← cells setup #[bad] [] #[] #[] (n-1) 1,
            ← cells setup #[bad] [] #[] #[] n 15,
            ← cells setup #[bad] [128] #[c] #[] n 15,
            ← cells setup #[bad] [] #[c] #[bad] n 15,
            ← cells setup #[bad] [128] #[c] #[bad] n 16,
            ← cells setup #[bad] [127] #[c] #[bad] n 13,
            ← cells setup #[inf] [1] #[Vector.replicate _ 255] #[bad] n 10,
            ← cells setup #[inf] [0] #[c] #[bad] n 14,
            ← cells setup #[inf,bad] [0,1] #[Vector.replicate _ 255,c] #[bad,inf] (required 2) 13,
            ← cells setup #[inf,inf] [0,1] #[c,Vector.replicate _ 255] #[bad,inf] (required 2) 10,
            ← cells setup #[] [] #[] #[] (required 0) 0,
            ← cells setup #[g] [0] #[c] #[inf] n 0,
            ← cells setup #[g] [127] #[ones _] #[inf] n 0,
            ← cells setup #[inf,inf] [127,0] #[c,c] #[inf,inf] (required 2) 0,
            ← cells setup #[c64,c64] [75,3] #[xs[75]!,xs[3]!] #[g,g] (required 2) 0,
            ← cells setup #[c64,linear,c64] [1,127,65] #[xs[1]!,linearCells[127]!,xs[65]!]
                #[g,inf,g] (required 3) 0,
            ← cells setup #[g,c64] [4,75] #[ones _,xs[75]!] #[inf,inf] (required 2) 0]
  | "recover" =>
    let cap := required 0
    let xs := Array.replicate 64 c
    let idx := List.range 64
    let subset := idx.map fun i => 2*i + i % 2
    let ys := degree64Cells
    return [← recover setup [] #[c] (cap-1) 1,
            ← recover setup [] #[c] cap 15,
            ← recover setup (List.range 63) (Array.replicate 63 c) cap 19,
            ← recover setup (List.range 129) (Array.replicate 129 c) cap 20,
            ← recover setup (128 :: List.replicate 63 0) xs cap 16,
            ← recover setup (List.replicate 64 0) xs cap 18,
            ← recover setup (idx.reverse) xs cap 18,
            ← recover setup idx (xs.set! 63 (Vector.replicate _ 255)) cap 10,
            ← recover setup (idx.map (2 * ·)) xs cap 0,
            ← recover setup (idx.map (fun i => 2*i+1)) (Array.replicate 64 (ones _)) cap 0,
            ← recover setup subset (subset.toArray.map fun i => ys[i]!) cap 0,
            ← recover setup (List.range 65) (linearCells.extract 0 65) cap 0,
            ← recover setup (List.range 128) ys cap 0]
  | _ => throw (IO.userError "unknown KZG operation")

def main (args : List String) : IO Unit := do
  let [op, path] := args | throw (IO.userError "expected operation and output file")
  let .ok setup := TrustedSetup.ofHex | throw (IO.userError "EthLib setup decode failed")
  let rows ← cases setup op
  IO.FS.writeBinFile path (rows.foldl (· ++ ·) (settings setup))
  IO.println s!"{op} {rows.length} EthLib vectors"
