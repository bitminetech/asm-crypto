import Models.HMACSHA256Image

namespace Crypto.HMACSHA256.KeyProfile

/-- The scalar and SHA-extension library archives share the helper instructions.
The linked call displacement is specific to the loader image. -/
inductive System where
  | linux
  | windows
  | macos
  deriving DecidableEq, Repr

def armSHAOffset : System → Bool → Int
  | .linux, false => -3408
  | .linux, true => -3472
  | .windows, _ => 17152
  | .macos, false => -1744
  | .macos, true => -1808

def x86SHAOffset : System → Bool → Int
  | .linux, false => -3952
  | .linux, true => -4032
  | .windows, _ => 22352
  | .macos, false => -1968
  | .macos, true => -2048

def replaceWord (image : Array UInt8) (position : Nat) (word : BitVec 32) : Array UInt8 :=
  let image := image.set! position (UInt8.ofNat word.toNat)
  let image := image.set! (position + 1) (UInt8.ofNat (word >>> 8).toNat)
  let image := image.set! (position + 2) (UInt8.ofNat (word >>> 16).toNat)
  image.set! (position + 3) (UInt8.ofNat (word >>> 24).toNat)

/-- Byte layout relative to the helper entry, after resolving the ARM64 BL. -/
def armKey (os : System) (accelerated : Bool) : Routine :=
  let displacement := armSHAOffset os accelerated - 0x74
  let word := 0x94000000#32 ||| (BitVec.ofInt 32 (displacement / 4) &&& 0x03ffffff#32)
  ⟨0, replaceWord ARM64.key.image 0x74 word⟩

/-- Byte layout relative to the helper entry, after resolving x86 CALL rel32. -/
def x86Key (os : System) (accelerated : Bool) : Routine :=
  let displacement := x86SHAOffset os accelerated - 0x44
  ⟨0, replaceWord X86_64.key.image 0x40 (BitVec.ofInt 32 displacement)⟩

def riscvSHAOffset : Int := -3728

/-- The two bytes after C.JR are fetched by Sail in its 32-bit instruction read. -/
def riscvReturnFetchSuffix : Array UInt8 := #[0x13, 0x00]

end Crypto.HMACSHA256.KeyProfile
