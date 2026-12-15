import Proofs.Secp256k1PointAffine.X86ParentPath
import Proofs.HMACSHA256.X86Return

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open PointAffineImage.X86_64 (instructions callSites)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (popInstruction)
open Crypto.P256.PointLoad.X86_64 (decodeChunk moveArgument addressArgument)

set_option maxHeartbeats 5500000
set_option maxRecDepth 13000

def saveSlots : List (GPR × Nat) := [(.rbx, 1), (.rbp, 1), (.r15, 2)]

def enter : List Instr :=
  saveSlots.map (fun (reg, width) => ⟨.push .q (.reg reg), width⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 96#64), 4⟩]

def savePointers : List Instr :=
  [moveArgument .rbx .rsi, moveArgument .rbp .rdi,
    ⟨.lea .q .r15 {ripRel := true, disp := 0x643#64}, 7⟩]

def initializeOne : List Instr :=
  (List.range 4).map fun i =>
    ⟨.mov .q (.mem (fromReg .rsp (BitVec.ofNat 64 (32 + 8 * i))))
      (.imm (if i = 0 then 1#64 else 0#64)), 9⟩

def powerArguments : List Instr :=
  [addressArgument .rdi .rbp 64 4, ⟨.lea .q .rsi {ripRel := true, disp := 0x764#64}, 7⟩,
    moveArgument .rdx .r15, moveArgument .rcx .rsp]

def powerJump : Instr := ⟨.call (.rel 81#64), 5⟩

def leave : List Instr :=
  ⟨.bin .add .q (.reg .rsp) (.imm 96#64), 4⟩ :: saveSlots.reverse.map popInstruction ++ [⟨.ret, 1⟩]

def callOffset (i : ProductIndex) : Nat := callSites[i.val + 1]!

def argumentOffset (i : ProductIndex) : Nat :=
  callOffset i - (((arguments (product i)).map Instr.len).sum)

def jump (i : ProductIndex) : Instr :=
  ⟨.call (.rel (BitVec.ofNat 64 (multiplyOffset - (callOffset i + 5)))), 5⟩

theorem frame_checked :
    checkPath 0 (enter ++ savePointers) = true ∧
    checkPath 21 initializeOne = true ∧
    checkPath 57 powerArguments = true ∧
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions 74 = some powerJump ∧
    checkPath 140 leave = true := by
  decide +kernel

theorem product_checked (i : ProductIndex) :
    checkPath (argumentOffset i) (arguments (product i)) = true ∧
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions (callOffset i) = some (jump i) := by
  have all : ∀ k : ProductIndex,
      checkPath (argumentOffset k) (arguments (product k)) = true ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions (callOffset k) = some (jump k) := by
    decide +kernel
  exact all i

end Crypto.Secp256k1.PointAffine.X86_64
