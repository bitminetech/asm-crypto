import Models.BlsFp2MulFpImage

namespace Crypto.BlsFp2MulFp

inductive Site where
  | low | high
  deriving DecidableEq

def Site.offset : Site → Nat
  | .low => 0
  | .high => 48

def Site.armOffset : Site → Nat
  | .low => 52
  | .high => 68

def Site.x86Offset : Site → Nat
  | .low => 34
  | .high => 51

def Site.rvOffset : Site → Nat
  | .low => 40
  | .high => 54

def sites : List Site := [.low, .high]

theorem call_offsets :
    sites.map Site.armOffset = arm64CallOffsets ∧ sites.map Site.x86Offset = x86CallOffsets ∧
      sites.map Site.rvOffset = riscvCallOffsets := by decide +kernel

end Crypto.BlsFp2MulFp
