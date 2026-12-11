import Models.Ed25519PointDoubleImage
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.Ed25519PointDouble.Plan
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.RISCV64.Generated.SailEd25519PointDoubleDecode

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (snapshotCode)
open Crypto.Keccak256 (byteLength)

def entryCode : List Op :=
  callerEnter 384 ++ [scalar (.add 8 0 11) 2] ++ snapshotCode 10#5 0 16

def returnCode : List Op := callerLeave 384

def fieldOffset : Operation → Nat
  | .multiply => mulOffset
  | .add => addOffset
  | .sub => subOffset

def setup (slot : Slot) (dst : Reg) : Op :=
  match slot with
  | .local 0 => scalar (.add dst 0 2) 2
  | .local n => scalar (.addi dst 2 (BitVec.ofNat 64 n)) 2
  | .output 0 => scalar (.add dst 0 8) 2
  | .output n => scalar (.addi dst 8 (BitVec.ofNat 64 n)) 4

def callStart (i : Cursor) : Nat :=
  if i.val < 11 then 126 + 10 * i.val else 236 + 12 * (i.val - 11)

def callSite (i : Cursor) : Nat :=
  callStart i + if i.val < 11 then 6 else 8

def callCode (i : Cursor) : List Op :=
  let s := stage i
  let a := setup s.left 10#5
  let b := setup s.right 11#5
  let d := setup s.dst 12#5
  (if i.val < 10 then [a, b, d] else [d, a, b]) ++
    [.core (.core (.jal 1#5 (BitVec.ofNat 64 (fieldOffset s.operation) -
      BitVec.ofNat 64 (callSite i))))]

def entryImage := instructions.take 47
def callImage (i : Cursor) := (instructions.drop (47 + 4 * i.val)).take 4
def returnImage := instructions.drop 103

theorem entry_decodes : entryImage.mapM decodeChunk = some entryCode := by decide +kernel

theorem return_decodes : returnImage.mapM decodeChunk = some returnCode := by decide +kernel

theorem calls_decode (i : Cursor) : (callImage i).mapM decodeChunk = some (callCode i) := by
  have checked : ∀ k, k ∈ List.finRange 14 →
      (callImage k).mapM decodeChunk = some (callCode k) :=
    fun k h => of_decide_eq_true (List.all_eq_true.mp
      (show (List.finRange 14).all (fun k => decide ((callImage k).mapM decodeChunk =
        some (callCode k))) = true by decide +kernel) k h)
  exact checked i (List.mem_finRange i)

end Crypto.Ed25519.PointDouble.RISCV64
