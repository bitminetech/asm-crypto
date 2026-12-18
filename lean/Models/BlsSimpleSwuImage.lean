import Models.BlsSwuGImage

namespace Crypto.BlsSimpleSwu

def arm64CallOffsets : List Nat := [52, 68, 80, 96, 200, 212, 228, 244, 256, 272, 284, 308, 324, 392, 404, 424, 436, 448, 464, 476, 608]
def arm64SquareDelta : Int := -8240
def arm64MulDelta : Int := -12960
def arm64AddDelta : Int := 45568
def arm64InverseDelta : Int := -7824
def arm64NegDelta : Int := 43984
def arm64ScalarDelta : Int := -21744
def arm64CurveDelta : Int := 688
def arm64SqrtDelta : Int := -7648
def arm64SignDelta : Int := -176
def arm64OneDelta : Nat := 35728
def arm64TableDelta : Nat := 36816
def arm64Instructions := Crypto.BlsSwuG.arm64SwuParentInstructions

def x86CallOffsets : List Nat := [38, 60, 78, 104, 228, 249, 275, 298, 315, 344, 365, 393, 422, 627, 648, 679, 700, 721, 747, 768, 1154]
def x86SquareDelta : Int := -14048
def x86MulDelta : Int := -14352
def x86AddDelta : Int := 56208
def x86InverseDelta : Int := -13664
def x86NegDelta : Int := 54384
def x86ScalarDelta : Int := -27056
def x86CurveDelta : Int := 1216
def x86SqrtDelta : Int := -13504
def x86SignDelta : Int := -144
def x86OneDelta : Nat := 44840
def x86TableDelta : Nat := 45832
def x86Instructions := Crypto.BlsSwuG.x86SwuParentInstructions

def x86ShaCallOffsets : List Nat := [38, 60, 78, 104, 228, 249, 275, 298, 315, 344, 365, 393, 422, 627, 648, 679, 700, 721, 747, 768, 1154]
def x86ShaSquareDelta : Int := -14048
def x86ShaMulDelta : Int := -14352
def x86ShaAddDelta : Int := 56096
def x86ShaInverseDelta : Int := -13664
def x86ShaNegDelta : Int := 54272
def x86ShaScalarDelta : Int := -27056
def x86ShaCurveDelta : Int := 1216
def x86ShaSqrtDelta : Int := -13504
def x86ShaSignDelta : Int := -144
def x86ShaOneDelta : Nat := 44840
def x86ShaTableDelta : Nat := 45832
def x86ShaInstructions := Crypto.BlsSwuG.x86ShaSwuParentInstructions

def riscvCallOffsets : List Nat := [72, 84, 92, 102, 142, 150, 162, 174, 182, 192, 200, 220, 230, 266, 274, 286, 294, 302, 312, 320, 366]
def riscvSquareDelta : Int := -5872
def riscvMulDelta : Int := -6064
def riscvAddDelta : Int := 40144
def riscvInverseDelta : Int := -5536
def riscvNegDelta : Int := 38176
def riscvScalarDelta : Int := -15424
def riscvCurveDelta : Int := 496
def riscvSqrtDelta : Int := -5392
def riscvSignDelta : Int := -128
def riscvOneDelta : Nat := 28544
def riscvTableDelta : Nat := 29536
def riscvInstructions := Crypto.BlsSwuG.riscvSwuParentInstructions
def riscvReturnFetchSuffix : Array UInt8 := #[19, 0]

end Crypto.BlsSimpleSwu
