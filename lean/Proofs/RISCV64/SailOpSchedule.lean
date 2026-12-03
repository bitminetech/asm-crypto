import Proofs.RISCV64.SailScheduling

namespace Crypto.RISCV64.SailPort

open LeanRV64D (instruction)

/-- A scheduled Sail trace with its architectural observations. Each
transition decodes its operands on the resumed machine, retires the same AST,
and computes the events from those operands and the related integer state. -/
inductive OpSchedule {α : Type} (project : Nat × instruction → Option α) (width : α → Nat)
    (apply : α → CPU → CPU) (observe : α → CPU → List Access) {P : Addr → Prop}
    (env : MemorySchedule P) : Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : OpSchedule project width apply observe env tick m s [] m s
  | cons {tick : Nat} {m next final : Machine} {s out : CPU} {op : α} {ast : instruction}
      {events : List (List Access)}
      (decoded : let cur := s.write (env.advance tick s); let r := resumeRAM m cur.mem
        decodeFetched r (instructionBits cur.mem cur.pc) = some (width op, .ok ast r))
      (projection : project (width op,ast) = some op)
      (step : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (tail : OpSchedule project width apply observe env (tick+1) next
        (apply op (s.write (env.advance tick s))) events final out) :
      OpSchedule project width apply observe env tick m s
        (observe op (s.write (env.advance tick s)) :: events) final out

end Crypto.RISCV64.SailPort
