import Models.Ed25519PublicKeyImage
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

def publicKeyImage := Ed25519PublicKeyImage.X86_64.public_key

def publicKeySave := callerEnter 200#64 7

def publicKeyExpandArgs : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩,
    ⟨.lea .q .rdi {base := some .rsp}, 4⟩]
def publicKeyMultiplyArgs : List Instr :=
  [⟨.lea .q .rdi {base := some .rsp, disp := 64#64}, 5⟩,
    ⟨.lea .q .rsi {base := some .rsp}, 4⟩, ⟨.lea .q .rdx {ripRel := true, disp := 0x1c88#64}, 7⟩]
def publicKeyEncodeArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.lea .q .rsi {base := some .rsp, disp := 64#64}, 5⟩]
def publicKeyRestore := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 200#64 7

theorem publicKey_decodes :
    (publicKeyImage.take 7).mapM seedDecode = some publicKeySave ∧
    ((publicKeyImage.drop 7).take 3).mapM seedDecode = some publicKeyExpandArgs ∧
    decodeAt seedDecode publicKeyImage 27 = some (seedCall (1040#64 - 32#64)) ∧
    ((publicKeyImage.drop 11).take 3).mapM seedDecode = some publicKeyMultiplyArgs ∧
    decodeAt seedDecode publicKeyImage 48 = some (seedCall (2640#64 - 53#64)) ∧
    ((publicKeyImage.drop 15).take 2).mapM seedDecode = some publicKeyEncodeArgs ∧
    decodeAt seedDecode publicKeyImage 61 = some (seedCall (4688#64 - 66#64)) ∧
    (publicKeyImage.drop 18).mapM seedDecode = some publicKeyRestore := by decide +kernel

end Crypto.Ed25519.PublicKey.X86_64
