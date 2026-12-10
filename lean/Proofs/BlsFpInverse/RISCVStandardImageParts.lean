import Models.BlsFpInverseStandardImage

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

/-- The separately certified JALR lies between the two scalar fragments. -/
def preludeImage : List (Array UInt8) := riscvInstructions.take 20

def tailImage : List (Array UInt8) := riscvInstructions.drop 21

end Crypto.BlsFpInverse.RISCV64.Standard
