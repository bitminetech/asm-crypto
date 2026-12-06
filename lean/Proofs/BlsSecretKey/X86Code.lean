import Models.BlsSecretKeyImage
import Proofs.KzgFrFromBytes.X86Code
import Proofs.KzgBitReversal.X86Code

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields)
open Crypto.ChaCha20.X86_64 (relative returnInstr)
open Crypto.Poly1305.X86_64 (loadWord saveWord move immediate)

def loadLimb (r : GPR) (offset : Val) (width : Nat) : List Instr :=
  [loadWord r .rdi offset width, ⟨.bswap .q r, 3⟩]

def loadKey : List Instr := loadLimb .rax 24 4 ++ loadLimb .rcx 16 4 ++ loadLimb .rdx 8 4 ++ loadLimb .r8 0 3

def combine : List Instr :=
  [move .r9 .rax, ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩,
    ⟨.bin .or .q (.reg .r9) (.reg .rdx), 3⟩, ⟨.bin .or .q (.reg .r9) (.reg .r8), 3⟩]

def compareLimb (op : BinKind) (dst : GPR) (limb site : Nat) : Instr :=
  ⟨.bin op .q (.reg dst) (.mem (relative (BitVec.ofInt 64 (modulusOffset + limb - (site + 7))))), 7⟩

def compare : List Instr :=
  [compareLimb .cmp .rax 0 0x27, move .r10 .rcx, compareLimb .sbb .r10 8 0x31,
    move .r10 .rdx, compareLimb .sbb .r10 16 0x3b, move .r10 .r8, compareLimb .sbb .r10 24 0x45]

def test : List Instr :=
  [⟨.bin .sbb .q (.reg .r10) (.reg .r10), 3⟩, ⟨.bin .test .q (.reg .r10) (.reg .r9), 3⟩,
    ⟨.jcc .e 0x15#64, 2⟩]

def success : List Instr :=
  [saveWord .rsi 0 .rax 3, saveWord .rsi 8 .rcx 4, saveWord .rsi 16 .rdx 4, saveWord .rsi 24 .r8 4,
    immediate .rax 0, returnInstr]

def failure : List Instr := [immediate .rax 4, returnInstr]

def program : List Instr := loadKey ++ combine ++ compare ++ test ++ success ++ failure

private def decodeCmp (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4F)
  guard ((← byte bytes) = 0x3B)
  let operands ← fields bytes (rex - 0x40)
  return .bin .cmp .q (.reg operands.r) operands.rm

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := (Crypto.Kzg.FrFromBytes.X86_64.decodeChunk bytes).or
    (Crypto.KzgBitReversal.X86_64.decodeChunk bytes) then return i
  let (op, width) ← (decodeCmp bytes).run 0
  return ⟨op, width⟩

theorem program_decodes : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsSecretKey.X86_64
