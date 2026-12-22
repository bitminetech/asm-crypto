import Models.Secp256k1SignImage

namespace Crypto.Secp256k1.Sign

inductive Child where
  | mac | multiply | affine | product | sum | power
  deriving DecidableEq

/-- The three non-seeding HMAC sites precede the two point operations and
    nine scalar operations. RISC-V also uses the retry pair for the first seed. -/
def operation (i : Fin 14) : Child :=
  match i.val with
  | 0 | 1 | 2 => .mac
  | 3 => .multiply
  | 4 => .affine
  | 9 => .sum
  | 11 => .power
  | _ => .product

def armX86Operation (i : Fin 16) : Child :=
  if h : i.val < 2 then .mac else operation ⟨i.val - 2, by omega⟩

theorem common_sites (i : Fin 14) : armX86Operation ⟨i.val+2,by omega⟩ = operation i := by
  simp [armX86Operation,show ¬i.val + 2 < 2 by omega]

end Crypto.Secp256k1.Sign
