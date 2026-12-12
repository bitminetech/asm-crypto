import Models.Ed25519PublicKeyEntryImage
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

def entryImage := EntryImage.X86_64.instructions

def save := callerEnter 200#64 7

def nop : Instr := ⟨.nop (some (.mem {base := some .rax})), 3⟩

def decode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x0f, 0x1f, 0x00] then some nop else seedDecode bytes

def expandSetup : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, nop,
    ⟨.lea .q .rsi {base := some .rsp}, 4⟩]

def mulSetup : List Instr :=
  [⟨.lea .q .rdi {base := some .rsp}, 4⟩,
    ⟨.lea .q .rsi {ripRel := true, disp := 0x1c8d#64}, 7⟩,
    ⟨.lea .q .rdx {base := some .rsp, disp := 64#64}, 5⟩]

def encodeSetup : List Instr :=
  [⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩, ⟨.lea .q .rdi {base := some .rsp, disp := 64#64}, 5⟩]

def restore := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 200#64 7

set_option maxRecDepth 8192 in
theorem entry_decodes :
    (entryImage.take 7).mapM decode = some save ∧
    ((entryImage.drop 7).take 3).mapM decode = some expandSetup ∧
    decodeAt decode entryImage 27 = some (seedCall (1040#64 - 32#64)) ∧
    ((entryImage.drop 11).take 3).mapM decode = some mulSetup ∧
    decodeAt decode entryImage 48 = some (seedCall (2640#64 - 53#64)) ∧
    ((entryImage.drop 15).take 2).mapM decode = some encodeSetup ∧
    decodeAt decode entryImage 61 = some (seedCall (4688#64 - 66#64)) ∧
    (entryImage.drop 18).mapM decode = some restore := by decide +kernel

end Crypto.Ed25519.PublicKey.X86_64.Qualified
