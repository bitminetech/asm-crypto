import Proofs.Ed25519PublicKey.RISCV64ExpandPrune

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

def clampLoadCode : List Op :=
  [scalar (.load .byte 5 8 0#64) 4, scalar (.andi 5 5 0xf8#64) 4,
    scalar (.store .byte 5 8 0#64) 4, scalar (.load .byte 5 8 31#64) 4,
    scalar (.andi 5 5 0x7f#64) 4]

def clampStoreCode : List Op := [scalar (.store .byte 5 8 31#64) 4]

def clampLoadImage := expandPruneImage.take 5
def clampOrImage := expandPruneImage[5]!
def clampStoreImage := expandPruneImage.drop 6
def expandReturnImage := Ed25519PublicKeyImage.RISCV64.expand.drop 39

def clampOr : NativeOp := .orImmediate 5#5 5#5 0x40#12
def clampLoaded (s : CPU) := execute clampLoadCode s
def clampMasked (s : CPU) := clampOr.step (clampLoaded s)

set_option maxRecDepth 8192 in
theorem runPrune_split (s : CPU) : runPrune s = execute clampStoreCode (clampMasked s) := rfl

end Crypto.Ed25519.PublicKey.RISCV64
