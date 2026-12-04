import Proofs.Borrow

namespace Crypto.X25519.Add

open Crypto.Baseline

def fieldRegion (address : Address) : Region := ⟨address, 32⟩

/-- An input byte inside the result is protected by its exclusive borrow. -/
def scope (result left right : Address) (fixed : Address → Prop) : BorrowScope where
  shared p := fixed p ∨
    (((fieldRegion left).Contains p ∨ (fieldRegion right).Contains p) ∧ ¬(fieldRegion result).Contains p)
  exclusive p := (fieldRegion result).Contains p

theorem protects_input {result left right p : Address} {fixed : Address → Prop}
    (within : (fieldRegion left).Contains p ∨ (fieldRegion right).Contains p) :
    (scope result left right fixed).protected p := by
  by_cases overlap : (fieldRegion result).Contains p
  · exact Or.inr overlap
  · exact Or.inl (Or.inr ⟨within, overlap⟩)

theorem fixed_protected {result left right p : Address} {fixed : Address → Prop}
    (within : fixed p) : (scope result left right fixed).protected p :=
  Or.inl (Or.inl within)

theorem permits_call {result left right : Address} {fixed : Address → Prop}
    {event : AccessEvent}
    (reads : ∀ p, event.reads p → fixed p ∨ (fieldRegion left).Contains p ∨ (fieldRegion right).Contains p)
    (writes : ∀ p, event.writes p → (fieldRegion result).Contains p)
    (release : ∀ p, ¬event.releases p) (permissions : ∀ p, ¬event.changesProtection p) :
    CallAccess (scope result left right fixed) event := by
  refine ⟨?_, writes, release, permissions⟩
  intro p rd
  rcases reads p rd with fixedByte | argument
  · exact fixed_protected fixedByte
  · exact protects_input argument

end Crypto.X25519.Add
