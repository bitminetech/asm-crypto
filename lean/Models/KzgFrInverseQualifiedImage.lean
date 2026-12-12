namespace Crypto.Kzg.FrInverse.Qualified

def arm64PowerDelta : Int := -260
def arm64ExponentDelta : Nat := 19724
def arm64Suffix : Array UInt8 := #[]
def arm64Prefix : List (Array UInt8) := [
  #[0xe2, 0x03, 0x01, 0xaa],
  #[0x41, 0x68, 0x02, 0x10],
  #[0xbd, 0xff, 0xff, 0x17]
]

def x86PowerDelta : Int := -331
def x86ExponentDelta : Nat := 21533
def x86Suffix : Array UInt8 := #[]
def x86Prefix : List (Array UInt8) := [
  #[0x48, 0x89, 0xf2],
  #[0x48, 0x8d, 0x35, 0x13, 0x54, 0x00, 0x00],
  #[0xe9, 0xa6, 0xfe, 0xff, 0xff]
]

def riscvPowerDelta : Int := -262
def riscvExponentDelta : Nat := 17338
def riscvSuffix : Array UInt8 := #[0x00, 0x00]
def riscvPrefix : List (Array UInt8) := [
  #[0x2e, 0x86],
  #[0x97, 0x45, 0x00, 0x00],
  #[0x93, 0x85, 0x85, 0x3b],
  #[0xc5, 0xbd]
]

end Crypto.Kzg.FrInverse.Qualified
