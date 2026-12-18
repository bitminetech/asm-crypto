namespace Crypto.BlsHashToG2

/-- The worker's own failure bypasses the immediate status write. -/
inductive Report where
  | ok | infinity | short

def Report.index : Report → Nat
  | .ok => 0
  | .infinity => 1
  | .short => 2

def Report.value : Report → Nat
  | .ok => 0
  | .infinity => 12
  | .short => 1

end Crypto.BlsHashToG2
