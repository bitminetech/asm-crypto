import Models.BlsFpSignBitStandardImage
import Proofs.BlsFpCanonical.X86StandardCode
import Proofs.BlsFpMul.X86Code

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86
open Crypto.BlsFpSignBit.Standard
open Crypto.ChaCha20.X86_64 (fromReg relative)
open Crypto.Poly1305.X86_64 (move saveWord)
open Crypto.HMACSHA256.X86_64 (returnCode)

def beforeCall : List Instr := Crypto.BlsFpCanonical.X86_64.StandardCall.prologue ++
  [move .rbx .rsi, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def call : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86CanonicalDelta - (x86CallOffset + 5)))), 5⟩

def readModulus (r : GPR) (next limb : Nat) : Instr :=
  ⟨.mov .q (.reg r) (.mem (relative (BitVec.ofInt 64 (x86ModulusDelta + 8 * limb - next)))), 7⟩

def subtractLimb (r : GPR) (limb : Nat) : Instr :=
  ⟨.bin (if limb = 0 then .sub else .sbb) .q (.reg r)
    (.mem {base := some .rsp, disp := BitVec.ofNat 64 (8 * limb)}), if limb = 0 then 4 else 5⟩

def lanes : List GPR := [.rax, .rcx, .rdx, .r8, .r9, .r10]
def nextLoads : List Nat := [33, 44, 56, 68, 80, 92]

def difference : List Instr :=
  (lanes.zip nextLoads).zipIdx.flatMap fun ((r, next), i) => [readModulus r next i, subtractLimb r i]

def compare : List Instr := lanes.zipIdx.map fun (r, i) => subtractLimb r i

def readBorrow : Instr := ⟨.setcc .b (.reg .rax), 3⟩
def widenBorrow : Instr := ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
def emit : Instr := saveWord .rbx 0#64 .rax 3
def mark : Instr := ⟨.bin .and .d (.reg .rax) (.imm 0), 3⟩
def afterCall : List Instr := difference ++ compare ++ [readBorrow, widenBorrow, emit, mark] ++ returnCode 56 4
def program : List Instr := beforeCall ++ [call] ++ afterCall

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x83, 0xe0, 0x00] then some mark
  else if bytes = #[0x0f, 0x92, 0xc0] then some readBorrow
  else if bytes = #[0x0f, 0xb6, 0xc0] then some widenBorrow
  else Crypto.Kzg.FrMul.X86_64.decodeChunk bytes

theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.BlsFpSignBit.X86_64.StandardCall
