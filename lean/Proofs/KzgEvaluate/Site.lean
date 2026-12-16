namespace Crypto.Kzg.Evaluate

/-- Distinguish the call sites even when they use the same field operation. -/
inductive Site
  | sub | batch | scale | weight | add | power | minus | factor | finish
  deriving DecidableEq

end Crypto.Kzg.Evaluate
