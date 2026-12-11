import Models.Ed25519PointAddImage
import Proofs.Ed25519PointAdd.Plan
import Proofs.Ed25519PointEncode.X86Code

namespace Crypto.Ed25519.PointAdd.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.SHA512Block.X86_64 (seedDecode)
private def location (r : GPR) (off : Nat) : Operand :=
  .mem {base := some r, disp := BitVec.ofNat 64 off}

def snapshotWord (src : GPR) (dst offset : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (location src offset), if offset = 0 then 3 else 4⟩,
    ⟨.mov .q (location .rsp (dst + offset)) (.reg .rax), if dst = 128 then 8 else if offset = 0 then 4 else 5⟩]

def entryCode : List Instr :=
  callerEnter 584 7 ++ [⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩] ++
    (List.range 16).flatMap (fun i => snapshotWord .rdi 0 (8*i)) ++
    (List.range 16).flatMap (fun i => snapshotWord .rsi 128 (8*i))

def returnCode : List Instr := Crypto.HMACSHA256.X86_64.returnCode 584 7

def fieldOffset : Operation → Nat
  | .multiply => mulOffset
  | .add => addOffset
  | .sub => subOffset

def setup (slot : Slot) (dst : GPR) : Instr :=
  match slot with
  | .coefficient => ⟨.lea .q dst {ripRel := true, disp := 0xcce#64}, 7⟩
  | .local n => ⟨.lea .q dst {base := some .rsp, disp := BitVec.ofNat 64 n},
    if n = 0 then 4 else if n < 128 then 5 else 8⟩
  | .output 0 => ⟨.mov .q (.reg dst) (.reg .rbx), 3⟩
  | .output n => ⟨.lea .q dst {base := some .rbx, disp := BitVec.ofNat 64 n}, 4⟩

def argumentCode (i : Cursor) : List Instr :=
  let s := stage i
  let a := setup s.left .rdi
  let b := setup s.right .rsi
  let d := setup s.dst .rdx
  if i.val = 7 ∨ 14 ≤ i.val then [d, a, b] else [a, b, d]

def callStart (i : Cursor) : Nat :=
  ((instructions.take (72 + 4 * i.val)).map Array.size).sum

def callSite (i : Cursor) : Nat := callStart i + ((argumentCode i).map Instr.len).sum

def callCode (i : Cursor) : List Instr :=
  argumentCode i ++ [⟨.call (.rel (BitVec.ofNat 64 (fieldOffset (stage i).operation) -
    BitVec.ofNat 64 (callSite i + 5))), 5⟩]

def entryImage := instructions.take 72
def returnImage := instructions.drop 144
def callImage (i : Cursor) := (instructions.drop (72 + 4 * i.val)).take 4

theorem entry_decodes : entryImage.mapM seedDecode = some entryCode := by decide +kernel

theorem return_decodes : returnImage.mapM seedDecode = some returnCode := by decide +kernel

theorem calls_decode (i : Cursor) : (callImage i).mapM seedDecode = some (callCode i) :=
  of_decide_eq_true (List.all_eq_true.mp
    (show (List.finRange 18).all (fun k => decide ((callImage k).mapM seedDecode =
       some (callCode k))) = true by decide +kernel) i (List.mem_finRange i))

end Crypto.Ed25519.PointAdd.X86_64
