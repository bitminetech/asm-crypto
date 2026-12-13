import Models.HMACKeyProfiles

namespace Crypto.HMACSHA256.FinishProfile

open KeyProfile (System replaceWord)

/-- SHA-256 entry displacement from the finishing helper. Both sites use
the same entry in the linked profile. -/
def armSHAOffset : System → Bool → Int
  | .linux, false => -3568
  | .linux, true => -3632
  | .windows, _ => 16992
  | .macos, false => -1904
  | .macos, true => -1968

def x86SHAOffset : System → Bool → Int
  | .linux, false => -4048
  | .linux, true => -4128
  | .windows, _ => 22256
  | .macos, false => -2064
  | .macos, true => -2144

def armInnerCall : Nat := 0x28
def armOuterCall : Nat := 0x9c
def x86InnerCall : Nat := 0x1c
def x86OuterCall : Nat := 0xaa
def riscvInnerCall : Nat := 0x22
def riscvOuterCall : Nat := 0xb8
def riscvSHAOffset : Int := -3904
def riscvReturnFetchSuffix : Array UInt8 := #[0x00, 0x00]

private def armCallWord (target : Int) (position : Nat) : BitVec 32 :=
  0x94000000#32 ||| (BitVec.ofInt 32 ((target - position) / 4) &&& 0x03ffffff#32)

def armFinish (os : System) (sha : Bool) : Routine :=
  let target := armSHAOffset os sha
  let image := replaceWord ARM64.finish.image armInnerCall (armCallWord target armInnerCall)
  ⟨0, replaceWord image armOuterCall (armCallWord target armOuterCall)⟩

private def x86Call (image : Array UInt8) (target : Int) (position : Nat) : Array UInt8 :=
  replaceWord image (position + 1) (BitVec.ofInt 32 (target - position - 5))

def x86Finish (os : System) (sha : Bool) : Routine :=
  let target := x86SHAOffset os sha
  let image := x86Call X86_64.finish.image target x86InnerCall
  ⟨0, x86Call image target x86OuterCall⟩

def armSHATarget (os : System) (sha : Bool) (base : BitVec 64) : BitVec 64 :=
  base + BitVec.ofInt 64 (armSHAOffset os sha)

def x86SHATarget (os : System) (sha : Bool) (base : BitVec 64) : BitVec 64 :=
  base + BitVec.ofInt 64 (x86SHAOffset os sha)

end Crypto.HMACSHA256.FinishProfile
