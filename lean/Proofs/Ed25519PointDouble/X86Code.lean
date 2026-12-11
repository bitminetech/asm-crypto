import Models.Ed25519PointDoubleImage
import Proofs.Ed25519PointDouble.Plan
import Proofs.Ed25519PointEncode.X86Code

namespace Crypto.Ed25519.PointDouble.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.SHA512Block.X86_64 (seedDecode)
private def location (r : GPR) (off : Nat) : Operand :=
  .mem {base := some r, disp := BitVec.ofNat 64 off}

def snapshotWord (offset : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (location .rdi offset), if offset = 0 then 3 else 4⟩,
    ⟨.mov .q (location .rsp offset) (.reg .rax), if offset = 0 then 4 else 5⟩]

def entryCode : List Instr :=
  callerEnter 392 7 ++ [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩] ++
    (List.range 16).flatMap (fun i => snapshotWord (8*i))

def returnCode : List Instr := Crypto.HMACSHA256.X86_64.returnCode 392 7

def fieldOffset : Operation → Nat
  | .multiply => mulOffset
  | .add => addOffset
  | .sub => subOffset

def setup (slot : Slot) (dst : GPR) : Instr :=
  match slot with
  | .local n => ⟨.lea .q dst {base := some .rsp, disp := BitVec.ofNat 64 n},
    if n = 0 then 4 else if n < 128 then 5 else 8⟩
  | .output 0 => ⟨.mov .q (.reg dst) (.reg .rbx), 3⟩
  | .output n => ⟨.lea .q dst {base := some .rbx, disp := BitVec.ofNat 64 n}, 4⟩

def argumentCode (i : Cursor) : List Instr :=
  let s := stage i
  let a := setup s.left .rdi
  let b := setup s.right .rsi
  let d := setup s.dst .rdx
  if i.val < 10 then [a, b, d] else [d, a, b]

def callStart (i : Cursor) : Nat :=
  ((instructions.take (40 + 4 * i.val)).map Array.size).sum

def callSite (i : Cursor) : Nat := callStart i + ((argumentCode i).map Instr.len).sum

def callCode (i : Cursor) : List Instr :=
  argumentCode i ++ [⟨.call (.rel (BitVec.ofNat 64 (fieldOffset (stage i).operation) -
    BitVec.ofNat 64 (callSite i + 5))), 5⟩]

def entryImage := instructions.take 40
def returnImage := instructions.drop 96
def callImage (i : Cursor) := (instructions.drop (40 + 4 * i.val)).take 4

theorem entry_decodes : entryImage.mapM seedDecode = some entryCode := by decide +kernel

theorem return_decodes : returnImage.mapM seedDecode = some returnCode := by decide +kernel

theorem calls_decode (i : Cursor) : (callImage i).mapM seedDecode = some (callCode i) :=
  of_decide_eq_true (List.all_eq_true.mp
    (show (List.finRange 14).all (fun k => decide ((callImage k).mapM seedDecode =
       some (callCode k))) = true by decide +kernel) i (List.mem_finRange i))

end Crypto.Ed25519.PointDouble.X86_64
