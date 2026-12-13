import Proofs.HMACSHA256.RISCV64SailPlacedCalls
import Proofs.HMACSHA256.RISCV64KeyPointers

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline

set_option maxRecDepth 16384

theorem entry_first_return_observation {base : Addr} {s : CPU}
    {key message : Crypto.Reference.ByteList} {capacity : Nat} {events : List (List Access)}
    (shape : EntryTrace base s key message capacity events) :
    events.getLast? = some [.fetch (routineAddress base entry + 0x12e#64) 2] := by
  have ret : (entryReturnEvents base s).getLast? =
      some [.fetch (routineAddress base entry + 0x12e#64) 2] := by
    simp only [entryReturnEvents, epilogueEvents, List.getLast?_append, List.getLast?_cons_cons,
      List.getLast?_singleton, BitVec.add_assoc, BitVec.reduceAdd, Option.some_or]
  unfold EntryTrace at shape
  split at shape
  · rw [shape, entrySmallEvents, List.getLast?_append, ret]
    rfl
  · obtain ⟨_, prepared, finishEvents, _, _, _, _, _, _, _, rfl⟩ := shape
    simp only [entrySuccessReturnEvents, List.getLast?_append, ret, Option.some_or]

end Crypto.HMACSHA256.RISCV64
