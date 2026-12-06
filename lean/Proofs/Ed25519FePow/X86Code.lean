import Models.Ed25519FePowImage
import Proofs.Ed25519PublicKey.X86EncodeImages

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Ed25519.PublicKey.X86_64
  (encoderMov snapshotWord pointDecode powerSave powerRestore powerSquareArgs powerProductArgs
    powerProbeLoad powerShift powerProbeTest powerLatchCode powerOutputCode)
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.X86_64.FieldReplay (decodeAt)

def powerSetup : List Instr :=
  [encoderMov .rbx .rdx, encoderMov .r13 .rsi] ++
  (List.range 4).flatMap (fun i => snapshotWord .rdi (8*i) (8*i)) ++
  (List.range 4).map (fun i => ⟨.mov .q
    (.mem {base := some .rsp, disp := BitVec.ofNat 64 (32+8*i)})
    (.imm (if i = 0 then 1#64 else 0#64)), 9⟩) ++
  [⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩]

def successStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

private def decodeRange (first count : Nat) := ((instructions.drop first).take count).mapM pointDecode

set_option maxRecDepth 8192 in
theorem power_decodes :
    decodeRange 0 7 = some powerSave ∧
    decodeRange 7 15 = some powerSetup ∧
    decodeRange 22 3 = some powerSquareArgs ∧
    decodeRange 26 4 = some powerProbeLoad ∧
    decodeRange 30 1 = some [powerShift] ∧
    decodeRange 31 2 = some powerProbeTest ∧
    decodeRange 33 3 = some powerProductArgs ∧
    decodeRange 37 2 = some powerLatchCode ∧
    decodeRange 39 8 = some powerOutputCode ∧
    decodeRange 47 1 = some [successStatus] ∧
    decodeRange 48 8 = some powerRestore ∧
    decodeAt pointDecode instructions 111 = some (seedCall (BitVec.ofNat 64 multiplierOffset - 116#64)) ∧
    decodeAt pointDecode instructions 151 = some (seedCall (BitVec.ofNat 64 multiplierOffset - 156#64)) := by
  decide +kernel

theorem multiplier_bytes : multiplierInstructions = Ed25519PublicKeyImage.X86_64.fe_mul := rfl

end Crypto.Ed25519.FePow.X86_64
