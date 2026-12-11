import Models.Ed25519PointAddImage
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.SHA512Block.RISCV64WideFrame
import Proofs.Ed25519PointAdd.Plan
import Proofs.Ed25519PublicKey.RISCV64PointSnapshot
import Proofs.RISCV64.Generated.SailEd25519PointAddDecode

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wideEnter wideLeave)
open Crypto.Ed25519.PublicKey.RISCV64 (snapshotCode)
open Crypto.Keccak256 (byteLength)

def entryCode : List Op :=
  wideEnter 576 ++ [scalar (.add 8 0 12) 2] ++ snapshotCode 10#5 0 16 ++ snapshotCode 11#5 128 16

def returnCode : List Op := wideLeave 576

def fieldOffset : Operation → Nat
  | .multiply => mulOffset
  | .add => addOffset
  | .sub => subOffset

def setup (slot : Slot) (dst : Reg) : Op :=
  match slot with
  | .coefficient => scalar (.auipc dst 0x1000#64) 4
  | .local 0 => scalar (.add dst 0 2) 2
  | .local n => scalar (.addi dst 2 (BitVec.ofNat 64 n)) 2
  | .output 0 => scalar (.add dst 0 8) 2
  | .output n => scalar (.addi dst 8 (BitVec.ofNat 64 n)) 4

def callIndex (i : Cursor) : Nat := 79 + 4 * i.val + if 7 < i.val then 1 else 0

def callStart (i : Cursor) : Nat := ((instructions.take (callIndex i)).map Array.size).sum

def argumentCode (i : Cursor) : List Op :=
  let s := stage i
  let a := setup s.left 10#5
  let b := setup s.right 11#5
  let d := setup s.dst 12#5
  if i.val = 7 then [d, a, b, scalar (.addi 11 11 (-0x53c#64)) 4]
  else if 14 ≤ i.val then [d, a, b] else [a, b, d]

def callSite (i : Cursor) : Nat := callStart i + ((argumentCode i).map Op.width).sum

def callCode (i : Cursor) : List Op :=
  argumentCode i ++ [.core (.core (.jal 1#5
    (BitVec.ofNat 64 (fieldOffset (stage i).operation) - BitVec.ofNat 64 (callSite i))))]

def entryImage := instructions.take 79
def callImage (i : Cursor) := (instructions.drop (callIndex i)).take (if i.val = 7 then 5 else 4)
def returnImage := instructions.drop 152

theorem entry_decodes : entryImage.mapM decodeChunk = some entryCode := by decide +kernel

theorem return_decodes : returnImage.mapM decodeChunk = some returnCode := by decide +kernel

theorem calls_decode (i : Cursor) : (callImage i).mapM decodeChunk = some (callCode i) := by
  have checked : ∀ k, k ∈ List.finRange 18 →
      (callImage k).mapM decodeChunk = some (callCode k) :=
    fun k h => of_decide_eq_true (List.all_eq_true.mp
      (show (List.finRange 18).all (fun k => decide ((callImage k).mapM decodeChunk =
        some (callCode k))) = true by decide +kernel) k h)
  exact checked i (List.mem_finRange i)

end Crypto.Ed25519.PointAdd.RISCV64
