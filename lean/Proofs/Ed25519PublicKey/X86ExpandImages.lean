import Models.Ed25519PublicKeyImage
import Proofs.X86_64.FieldReplay
import Proofs.SHA512Block.X86SeedWrapperImages
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64.FieldReplay (decodeAt)

def expandImage (windows : Bool) :=
  if windows then Ed25519PublicKeyImage.X86_64.expand.set 21 Ed25519PublicKeyImage.X86_64.expand_windowsSha512Call
  else Ed25519PublicKeyImage.X86_64.expand

def hashOffset (windows : Bool) : Val := if windows then 30768#64 else -3664#64
def expandCall (windows : Bool) : Instr := ⟨.call (.rel (hashOffset windows - 89#64)), 5⟩
def expandSave := callerEnter 72#64 4
def expandRestore := returnCode 72#64 4

def atBase (r : GPR) (off : Val) : Operand := .mem {base := some r, disp := off}

def expandDescriptorHeader : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (atBase .rsp 0) (.imm 56#64), 8⟩,
    ⟨.mov .q (atBase .rsp 8) (.imm 24#64), 9⟩, ⟨.mov .q (atBase .rsp 16) (.imm 32#64), 9⟩]

def expandWord (i : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (atBase .rsi (BitVec.ofNat 64 (8*i))), if i = 0 then 3 else 4⟩,
    ⟨.mov .q (atBase .rsp (BitVec.ofNat 64 (24+8*i))) (.reg .rax), 5⟩]

def expandDescriptorPayload : List Instr := (List.range 4).flatMap expandWord
def expandHashArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩]

def clampLow : Instr := ⟨.bin .and .b (atBase .rbx 0) (.imm (-8#64)), 3⟩
def clampLastAnd : Instr := ⟨.bin .and .b (atBase .rbx 31) (.imm 127#64), 4⟩
def clampLastOr : Instr := ⟨.bin .or .b (atBase .rbx 31) (.imm 64#64), 4⟩
def expandClamp : List Instr := [clampLow, clampLastAnd, clampLastOr]

def expandDecode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x80, 0x23, 0xf8] then some clampLow
  else if bytes = #[0x80, 0x63, 0x1f, 0x7f] then some clampLastAnd
  else if bytes = #[0x80, 0x4b, 0x1f, 0x40] then some clampLastOr
  else Crypto.SHA512Block.X86_64.seedDecode bytes

set_option maxRecDepth 8192 in
theorem expand_decodes (windows : Bool) :
    ((expandImage windows).take 7).mapM expandDecode = some expandSave ∧
    (((expandImage windows).drop 7).take 4).mapM expandDecode = some expandDescriptorHeader ∧
    (((expandImage windows).drop 11).take 8).mapM expandDecode = some expandDescriptorPayload ∧
    (((expandImage windows).drop 19).take 2).mapM expandDecode = some expandHashArgs ∧
    decodeAt expandDecode (expandImage windows) 84 = some (expandCall windows) ∧
    (((expandImage windows).drop 22).take 3).mapM expandDecode = some expandClamp ∧
    ((expandImage windows).drop 25).mapM expandDecode = some expandRestore := by cases windows <;> decide +kernel

end Crypto.Ed25519.PublicKey.X86_64
