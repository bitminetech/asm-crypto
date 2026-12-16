namespace Crypto.Kzg.QuotientInDomain

/-- Calls after the domain setup. The two subtraction sites and the three
    Montgomery products have distinct operand layouts. -/
inductive Site
  | sub | mul | batch | diff | scale | weight | add
  deriving DecidableEq

end Crypto.Kzg.QuotientInDomain
