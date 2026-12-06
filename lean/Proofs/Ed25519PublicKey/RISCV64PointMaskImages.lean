import Proofs.Ed25519PublicKey.RISCV64PointMask

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

def maskLoadCode : List Op :=
  [scalar (.srli 5 18 3#6) 4, scalar (.add 5 5 9) 2, scalar (.load .byte 5 5 0) 4,
    scalar (.andi 6 18 7#64) 4]

def maskTailCode : List Op :=
  [scalar (.andi 5 5 1#64) 4, .core (.core (.sub 6 0 5)),
    scalar (.add 7 0 2) 2, scalar (.addi 28 2 128#64) 4]

def maskLoadImage := pointMaskImage.take 4
def maskShiftImage := pointMaskImage[4]!
def maskTailImage := pointMaskImage.drop 5

def maskLoaded (s : CPU) := execute maskLoadCode s
def maskShifted (s : CPU) := (Crypto.X25519.Invert.RISCV64.Op.shiftRight 5#5 5#5 6#5).step (maskLoaded s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in

theorem maskRun_split (s : CPU) : maskRun s = execute maskTailCode (maskShifted s) := rfl

end Crypto.Ed25519.PublicKey.RISCV64
