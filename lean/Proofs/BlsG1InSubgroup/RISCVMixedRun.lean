import Proofs.BlsG1InSubgroup.RISCVFieldRetirement
import Proofs.BlsG1InSubgroup.RISCVScalarPair

namespace Crypto.BlsG1InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort

/-- Consecutive scheduled segments can use different checked instruction projections. -/
inductive MixedRun {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : MixedRun env tick m s [] m s
  | poly {tick : Nat} {m n out : Machine} {s t final : CPU} {first last : List (List Access)}
      (head : OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step
        Crypto.Poly1305.RISCV64.Op.accesses env tick m s first n t)
      (tail : MixedRun env (tick+first.length) n t last out final) :
      MixedRun env tick m s (first++last) out final
  | aes {tick : Nat} {m n out : Machine} {s t final : CPU} {first last : List (List Access)}
      (head : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s first n t)
      (tail : MixedRun env (tick+first.length) n t last out final) :
      MixedRun env tick m s (first++last) out final
  | scalar {tick : Nat} {m n out : Machine} {s t final : CPU} {first last : List (List Access)}
      (head : Crypto.BlsG1Mul.Standard.RISCV64.SailRun env tick m s first n t)
      (tail : MixedRun env (tick+first.length) n t last out final) :
      MixedRun env tick m s (first++last) out final

theorem MixedRun.append {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n out : Machine} {s t final : CPU} {first last : List (List Access)}
    (head : MixedRun env tick m s first n t) (tail : MixedRun env (tick+first.length) n t last out final) :
    MixedRun env tick m s (first++last) out final := by
  induction head with
  | nil => exact tail
  | @poly tick m n out s t result a b first rest ih =>
    apply (show MixedRun env tick m s (a ++ (b ++ last)) _ _ from ?_) |> (by simpa [List.append_assoc] using ·)
    exact MixedRun.poly first (ih (by simpa [List.length_append,Nat.add_assoc] using tail))
  | @aes tick m n out s t result a b first rest ih =>
    apply (show MixedRun env tick m s (a ++ (b ++ last)) _ _ from ?_) |> (by simpa [List.append_assoc] using ·)
    exact MixedRun.aes first (ih (by simpa [List.length_append,Nat.add_assoc] using tail))
  | @scalar tick m n out s t result a b first rest ih =>
    apply (show MixedRun env tick m s (a ++ (b ++ last)) _ _ from ?_) |> (by simpa [List.append_assoc] using ·)
    exact MixedRun.scalar first (ih (by simpa [List.length_append,Nat.add_assoc] using tail))


#print axioms MixedRun.append

end Crypto.BlsG1InSubgroup.RISCV64
