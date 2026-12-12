import Models.Ed25519PublicKeyImage
import Proofs.X86_64.FieldReplay
import Proofs.SHA512Block.X86SeedWrapperImages
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.Expand.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64.FieldReplay (decodeAt)

inductive LinkProfile where
  | unix
  | windowsBaseline
  | windowsSha

def windowsShaCall : Array UInt8 := #[0xe8, 0x27, 0x78, 0x00, 0x00]

def expandImage (windows : LinkProfile) :=
  let old := match windows with
    | .unix => Ed25519PublicKeyImage.X86_64.expand
    | .windowsBaseline => Ed25519PublicKeyImage.X86_64.expand.set 21 Ed25519PublicKeyImage.X86_64.expand_windowsSha512Call
    | .windowsSha => Ed25519PublicKeyImage.X86_64.expand.set 21 windowsShaCall
  let moved := old.set 7 #[0x48, 0x89, 0xf3]
  let first := moved.set 11 #[0x48, 0x8b, 0x07]
  let second := first.set 13 #[0x48, 0x8b, 0x47, 0x08]
  let third := second.set 15 #[0x48, 0x8b, 0x47, 0x10]
  third.set 17 #[0x48, 0x8b, 0x47, 0x18]

def hashOffset (windows : LinkProfile) : Val := match windows with
  | .unix => -3664#64
  | .windowsBaseline => 30768#64
  | .windowsSha => 30848#64
def expandCall (windows : LinkProfile) : Instr := ⟨.call (.rel (hashOffset windows - 89#64)), 5⟩
def expandSave := callerEnter 72#64 4
def expandRestore := returnCode 72#64 4

def atBase (r : GPR) (off : Val) : Operand := .mem {base := some r, disp := off}

def expandDescriptorHeader : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (atBase .rsp 0) (.imm 56#64), 8⟩,
    ⟨.mov .q (atBase .rsp 8) (.imm 24#64), 9⟩, ⟨.mov .q (atBase .rsp 16) (.imm 32#64), 9⟩]

def expandWord (i : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (atBase .rdi (BitVec.ofNat 64 (8*i))), if i = 0 then 3 else 4⟩,
    ⟨.mov .q (atBase .rsp (BitVec.ofNat 64 (24+8*i))) (.reg .rax), 5⟩]

def expandDescriptorPayload : List Instr := (List.range 4).flatMap expandWord
def expandHashArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩]

def clampLow : Instr := ⟨.bin .and .b (atBase .rbx 0) (.imm (-8#64)), 3⟩
def clampLastAnd : Instr := ⟨.bin .and .b (atBase .rbx 31) (.imm 127#64), 4⟩
def clampLastOr : Instr := ⟨.bin .or .b (atBase .rbx 31) (.imm 64#64), 4⟩
def expandClamp : List Instr := [clampLow, clampLastAnd, clampLastOr]

def expandDecode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0x89, 0xf3] then expandDescriptorHeader[0]?
  else if bytes = #[0x48, 0x8b, 0x07] then (expandWord 0)[0]?
  else if bytes = #[0x48, 0x8b, 0x47, 0x08] then (expandWord 1)[0]?
  else if bytes = #[0x48, 0x8b, 0x47, 0x10] then (expandWord 2)[0]?
  else if bytes = #[0x48, 0x8b, 0x47, 0x18] then (expandWord 3)[0]?
  else if bytes = #[0x80, 0x23, 0xf8] then some clampLow
  else if bytes = #[0x80, 0x63, 0x1f, 0x7f] then some clampLastAnd
  else if bytes = #[0x80, 0x4b, 0x1f, 0x40] then some clampLastOr
  else Crypto.SHA512Block.X86_64.seedDecode bytes

set_option maxRecDepth 8192 in
theorem expand_decodes (windows : LinkProfile) :
    ((expandImage windows).take 7).mapM expandDecode = some expandSave ∧
    (((expandImage windows).drop 7).take 4).mapM expandDecode = some expandDescriptorHeader ∧
    (((expandImage windows).drop 11).take 8).mapM expandDecode = some expandDescriptorPayload ∧
    (((expandImage windows).drop 19).take 2).mapM expandDecode = some expandHashArgs ∧
    decodeAt expandDecode (expandImage windows) 84 = some (expandCall windows) ∧
    (((expandImage windows).drop 22).take 3).mapM expandDecode = some expandClamp ∧
    ((expandImage windows).drop 25).mapM expandDecode = some expandRestore := by cases windows <;> decide +kernel

end Crypto.Ed25519.Expand.X86_64
