namespace Crypto.BlsSign

/-- A parser or hash failure bypasses the immediate status write. -/
inductive Report where
  | ok | short

def Report.index : Report → Nat
  | .ok => 0
  | .short => 1

def Report.value : Report → Nat
  | .ok => 0
  | .short => 1

theorem Report.code (r : Report) : r.value = r.index := by cases r <;> rfl

#print axioms Report.code

end Crypto.BlsSign
