import Models.KzgChallengeProfiles

namespace Crypto.Kzg.Challenge

/-- Exact linked entry bytes and linked callee offsets, measured from wrapper entry. -/
structure LinkedImage where
  code : ByteArray
  shaOffset : Int
  digestOffset : Int

namespace ARM64

def shaCallOffset : Nat := 176
def shaCallWidth : Nat := 4

end ARM64

def Profiles.Linked.image (linked : Profiles.Linked) : LinkedImage where
  code := ⟨linked.instructions⟩
  shaOffset := linked.shaDelta
  digestOffset := linked.digestDelta

namespace X86_64

def shaCallOffset : Nat := 142
def shaCallWidth : Nat := 5

end X86_64

namespace RISCV64

def shaCallOffset : Nat := 182
def shaCallWidth : Nat := 4

end RISCV64

end Crypto.Kzg.Challenge
