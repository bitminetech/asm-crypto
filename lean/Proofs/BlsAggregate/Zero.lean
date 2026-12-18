namespace Crypto.BlsAggregate

inductive ZeroSite where
  | infinityX | infinityYZ

def ZeroSite.pairs : ZeroSite → Nat
  | .infinityX => 3
  | .infinityYZ => 9

def ZeroSite.offset : ZeroSite → Nat
  | .infinityX => 48
  | .infinityYZ => 144

def ZeroSite.dest (site : ZeroSite) (stack : BitVec 64) := stack + BitVec.ofNat 64 site.offset

def ZeroSite.words (site : ZeroSite) := 2 * site.pairs

theorem words_range (site : ZeroSite) : site.words = 6 ∨ site.words = 18 := by
  cases site <;> decide +kernel

#print axioms words_range

end Crypto.BlsAggregate
