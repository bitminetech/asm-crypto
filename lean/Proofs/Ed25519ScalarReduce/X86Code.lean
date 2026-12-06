import Models.Ed25519ScalarReduceImage
import Proofs.Poly1305.X86CallerFrame
import Proofs.SHA512Block.X86SeedDirectCall

namespace Crypto.Ed25519.ScalarReduce.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

def image := ScalarReduceImage.X86_64.instructions
def modulusDelta : Val := 0x1710
def mulDelta : Val := 0xf0
def addDelta : Val := 0x4c0

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def addr (dst src : GPR) (offset : Val) (size : Nat) : Instr :=
  ⟨.lea .q dst {base := some src, disp := offset}, size⟩

def copyWord (index : Nat) : List Instr :=
  let offset := BitVec.ofNat 64 (8 * index)
  [⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := offset}), if index = 0 then 3 else 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := offset}) (.reg .rax), if index = 0 then 4 else 5⟩]

def setup : List Instr :=
  callerEnter 136 7 ++ [move .rbx .rsi,
    ⟨.lea .q .rbp {ripRel := true, disp := modulusDelta - 27}, 7⟩] ++
    (List.range 8).flatMap copyWord

def mulLowerArgs : List Instr :=
  [move .rdi .rsp, addr .rsi .rbp 72 4, move .rdx .rbp, addr .rcx .rsp 64 5]

def mulUpperArgs : List Instr :=
  [addr .rdi .rsp 32 5, addr .rsi .rbp 104 4, move .rdx .rbp, addr .rcx .rsp 96 5]

def addArgs : List Instr :=
  [move .rdi .rsp, addr .rsi .rsp 64 5, addr .rdx .rsp 96 5, move .rcx .rbp]

def finalArgs : List Instr :=
  [⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 1), 9⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 0), 9⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩,
   move .rdi .rsp, addr .rsi .rsp 32 5, move .rdx .rbp, move .rcx .rbx]

def release : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩] ++ returnCode 136 7

def code : List Instr :=
  setup ++ mulLowerArgs ++ [seedCall (mulDelta - 117)] ++
    mulUpperArgs ++ [seedCall (mulDelta - 139)] ++
    addArgs ++ [seedCall (addDelta - 160)] ++
    finalArgs ++ [seedCall (mulDelta - 215)] ++ release

theorem exact_code : image.mapM seedDecode = some code := by decide +kernel

theorem call_sites :
    decodeAt seedDecode image 112 = some (seedCall (mulDelta - 117)) ∧
    decodeAt seedDecode image 134 = some (seedCall (mulDelta - 139)) ∧
    decodeAt seedDecode image 155 = some (seedCall (addDelta - 160)) ∧
    decodeAt seedDecode image 210 = some (seedCall (mulDelta - 215)) := by decide +kernel

end Crypto.Ed25519.ScalarReduce.X86_64
