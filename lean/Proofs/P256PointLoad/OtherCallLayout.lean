import Proofs.P256PointLoad.Decode
import Proofs.Poly1305.Layout

namespace Crypto.P256.PointLoad

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

namespace X86_64

open X86

private def calls : List (Nat × Int) :=
  [(0xe6, 0x1180), (0xfb, 0x1180), (0x12e, 0x1180), (0x142, 0x1180),
   (0x155, 0x1540), (0x16a, 0x1540), (0x180, 0x15b0), (0x198, 0x1540), (0x1ad, 0x1180)]

private def bytes := PointLoadImage.X86_64.instructions

def atOffset (offset : Nat) : Option Instr :=
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes) offset

theorem calls_link : linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow 0 bytes calls 0x1ff = true := by
  decide +kernel

def moveArgument (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def addressArgument (dst src : GPR) (offset : BitVec 64) (width : Nat) : Instr :=
  ⟨.lea .q dst {base := some src, disp := offset}, width⟩

def callArguments : Fin 9 → List Instr
  | 0 => [moveArgument .rdi .rbx, addressArgument .rsi .rsp 0 4, addressArgument .rdx .r15 72 4, moveArgument .rcx .r15]
  | 1 => [addressArgument .rdi .rbx 32 4, addressArgument .rsi .rsp 32 5, addressArgument .rdx .r15 72 4, moveArgument .rcx .r15]
  | 2 => [addressArgument .rdi .rsp 64 5, moveArgument .rsi .rbx, moveArgument .rdx .rbx, moveArgument .rcx .r15]
  | 3 => [addressArgument .rdi .rsp 0 4, addressArgument .rsi .rsp 64 5, moveArgument .rdx .rbx, moveArgument .rcx .r15]
  | 4 => [addressArgument .rdi .rsp 96 5, moveArgument .rsi .rbx, moveArgument .rdx .rbx, moveArgument .rcx .r15]
  | 5 => [addressArgument .rdi .rsp 32 5, addressArgument .rsi .rsp 96 5, moveArgument .rdx .rbx, moveArgument .rcx .r15]
  | 6 => [addressArgument .rdi .rsp 64 5, addressArgument .rsi .rsp 0 4, addressArgument .rdx .rsp 32 5, moveArgument .rcx .r15]
  | 7 => [addressArgument .rdi .rsp 0 4, addressArgument .rsi .rsp 64 5,
      ⟨.lea .q .rdx {ripRel := true, disp := 0x1593}, 7⟩, moveArgument .rcx .r15]
  | 8 => [addressArgument .rdi .rsp 96 5, addressArgument .rsi .rbx 32 4, addressArgument .rdx .rbx 32 4, moveArgument .rcx .r15]

def argumentOffset (i : Fin 9) : Nat := #[0xd8, 0xeb, 0x120, 0x133, 0x147, 0x15a, 0x16f, 0x185, 0x19d][i]

private def checkArguments (offset : Nat) : List Instr → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + op.len) tail

theorem arguments_link : ∀ i : Fin 9, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk scalar)

private def calls : List (Nat × Int) :=
  [(0x332, 0xcb0), (0x342, 0xcb0), (0x36e, 0xcb0), (0x37a, 0xcb0),
   (0x386, 0x1130), (0x392, 0x1130), (0x39e, 0x1220), (0x3b0, 0x1130), (0x3c0, 0xcb0)]

private def bytes := PointLoadImage.RISCV64.instructions

def atOffset (offset : Nat) : Option Op :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength bytes) 0 bytes) offset

theorem calls_link : linkedLayout decodeChunk Op.width Crypto.Poly1305.RISCV64.flow 0 bytes calls 0x410 = true := by
  decide +kernel

def moveArgument (dst src : Reg) : Op := scalar (.add dst 0 src) 2
def addressArgument (dst src : Reg) (offset : BitVec 64) (width : Nat) : Op := scalar (.addi dst src offset) width

def callArguments : Fin 9 → List Op
  | 0 => [moveArgument 10 9, moveArgument 11 2, addressArgument 12 27 72 4, moveArgument 13 27]
  | 1 => [addressArgument 10 9 32 4, addressArgument 11 2 32 2, addressArgument 12 27 72 4, moveArgument 13 27]
  | 2 => [addressArgument 10 2 64 2, moveArgument 11 9, moveArgument 12 9, moveArgument 13 27]
  | 3 => [moveArgument 10 2, addressArgument 11 2 64 2, moveArgument 12 9, moveArgument 13 27]
  | 4 => [addressArgument 10 2 96 2, moveArgument 11 9, moveArgument 12 9, moveArgument 13 27]
  | 5 => [addressArgument 10 2 32 2, addressArgument 11 2 96 2, moveArgument 12 9, moveArgument 13 27]
  | 6 => [addressArgument 10 2 64 2, moveArgument 11 2, addressArgument 12 2 32 2, moveArgument 13 27]
  | 7 => [moveArgument 10 2, addressArgument 11 2 64 2,
      scalar (.auipc 12 4096) 4, addressArgument 12 12 82 4, moveArgument 13 27]
  | 8 => [addressArgument 10 2 96 2, addressArgument 11 9 32 4, addressArgument 12 9 32 4, moveArgument 13 27]

def argumentOffset (i : Fin 9) : Nat := #[0x328, 0x336, 0x366, 0x372, 0x37e, 0x38a, 0x396, 0x3a2, 0x3b4][i]

private def checkArguments (offset : Nat) : List Op → Bool
  | [] => true
  | op :: tail => decide (atOffset offset = some op) && checkArguments (offset + op.width) tail

theorem arguments_link : ∀ i : Fin 9, checkArguments (argumentOffset i) (callArguments i) = true := by
  decide +kernel

end RISCV64
end Crypto.P256.PointLoad
