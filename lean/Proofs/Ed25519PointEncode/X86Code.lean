import Models.Ed25519PointEncodeImage
import Proofs.Poly1305.X86CallerFrame
import Proofs.SHA512Block.X86SeedDirectCall
import Proofs.X86_64.FieldReplay

namespace Crypto.Ed25519.PointEncode.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.SHA512Block.X86_64 (seedCall seedDecode)
open Crypto.X86_64.FieldReplay (decodeAt)

def encodeImage := instructions
def encodeSave := callerEnter 104#64 4
def encodeRestore := returnCode 104#64 4

def encoderMov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def encoderLea (dst base : GPR) (off len : Nat) : Instr :=
  ⟨.lea .q dst {base := some base, disp := BitVec.ofNat 64 off}, len⟩

def encodePowerArgs : List Instr :=
  [encoderMov .rbx .rsi, encoderMov .rbp .rdi, encoderLea .rdi .rbp 64 4,
    ⟨.lea .q .rsi {ripRel := true, disp := 2337#64}, 7⟩, encoderMov .rdx .rsp]
def encodeXArgs : List Instr := [encoderLea .rdx .rsp 32 5, encoderMov .rdi .rbp, encoderMov .rsi .rsp]
def encodeYArgs : List Instr := [encoderLea .rdx .rsp 64 5, encoderLea .rdi .rbp 32 4, encoderMov .rsi .rsp]
def encodeFreezeXArgs : List Instr := [encoderLea .rdi .rsp 32 5, encoderMov .rsi .rsp]
def encodeFreezeYArgs : List Instr := [encoderLea .rdi .rsp 64 5, encoderLea .rsi .rsp 32 5]

def loadLocal (dst : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}), 5⟩
def storeOutput (src : GPR) (off : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rbx, disp := BitVec.ofNat 64 off}) (.reg src), if off = 0 then 3 else 4⟩

def encodeFinishCode : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩, ⟨.shift .shl .q (.reg .rcx) (.imm8 63#8), 4⟩,
    loadLocal .rdx 56, ⟨.bin .or .q (.reg .rdx) (.reg .rcx), 3⟩, storeOutput .rdx 24] ++
  (List.range 3).flatMap (fun i => [loadLocal .rdx (32+8*i), storeOutput .rdx (8*i)])

set_option maxRecDepth 32768 in
theorem encode_decodes :
    ((encodeImage.drop 0).take 7).mapM seedDecode = some encodeSave ∧
    ((encodeImage.drop 7).take 5).mapM seedDecode = some encodePowerArgs ∧
    ((encodeImage.drop 13).take 3).mapM seedDecode = some encodeXArgs ∧
    ((encodeImage.drop 17).take 3).mapM seedDecode = some encodeYArgs ∧
    ((encodeImage.drop 21).take 2).mapM seedDecode = some encodeFreezeXArgs ∧
    ((encodeImage.drop 24).take 2).mapM seedDecode = some encodeFreezeYArgs ∧
    ((encodeImage.drop 27).take 11).mapM seedDecode = some encodeFinishCode ∧
    ((encodeImage.drop 38).take 8).mapM seedDecode = some encodeRestore ∧
    decodeAt seedDecode encodeImage 34 = some (seedCall (BitVec.ofNat 64 powerOffset - 39#64)) ∧
    decodeAt seedDecode encodeImage 50 = some (seedCall (BitVec.ofNat 64 multiplyOffset - 55#64)) ∧
    decodeAt seedDecode encodeImage 67 = some (seedCall (BitVec.ofNat 64 multiplyOffset - 72#64)) ∧
    decodeAt seedDecode encodeImage 80 = some (seedCall (BitVec.ofNat 64 freezeOffset - 85#64)) ∧
    decodeAt seedDecode encodeImage 95 = some (seedCall (BitVec.ofNat 64 freezeOffset - 100#64)) := by
  repeat' apply And.intro
  all_goals first | rfl | decide +kernel

end Crypto.Ed25519.PointEncode.X86_64
