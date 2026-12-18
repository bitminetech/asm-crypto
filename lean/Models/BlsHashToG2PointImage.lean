import Models.BlsIsoMapG2Image

namespace Crypto.BlsHashToG2Point

def arm64CallOffsets : List Nat := [76, 88, 100, 112, 124, 136, 152, 168, 180, 196, 212]
def arm64XmdDelta : Int := -4064
def arm64FieldDelta : Int := -3456
def arm64SwuDelta : Int := -3072
def arm64IsoDelta : Int := -2224
def arm64AddDelta : Int := -9216
def arm64ClearDelta : Int := -256
def arm64Instructions := Crypto.BlsIsoMapG2.arm64PointParentInstructions

def x86CallOffsets : List Nat := [63, 79, 95, 114, 133, 152, 176, 200, 219, 245, 268]
def x86XmdDelta : Int := -6016
def x86FieldDelta : Int := -5392
def x86SwuDelta : Int := -5008
def x86IsoDelta : Int := -3664
def x86AddDelta : Int := -15936
def x86ClearDelta : Int := -320
def x86Instructions := Crypto.BlsIsoMapG2.x86PointParentInstructions

def x86ShaCallOffsets : List Nat := [63, 79, 95, 114, 133, 152, 176, 200, 219, 245, 268]
def x86ShaXmdDelta : Int := -6016
def x86ShaFieldDelta : Int := -5392
def x86ShaSwuDelta : Int := -5008
def x86ShaIsoDelta : Int := -3664
def x86ShaAddDelta : Int := -15936
def x86ShaClearDelta : Int := -320
def x86ShaInstructions := Crypto.BlsIsoMapG2.x86ShaPointParentInstructions

def riscvCallOffsets : List Nat := [74, 86, 98, 110, 122, 134, 148, 162, 174, 190, 204]
def riscvXmdDelta : Int := -3664
def riscvFieldDelta : Int := -3056
def riscvSwuDelta : Int := -2192
def riscvIsoDelta : Int := -1568
def riscvAddDelta : Int := -6592
def riscvClearDelta : Int := -224
def riscvInstructions := Crypto.BlsIsoMapG2.riscvPointParentInstructions
def riscvReturnFetchSuffix : Array UInt8 := #[89, 113]

end Crypto.BlsHashToG2Point
