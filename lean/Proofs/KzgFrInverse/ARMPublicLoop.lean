import Proofs.KzgFrInverse.ARMPublicRound

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

attribute [local irreducible] roundResult

private theorem compose {base : Word} {s t u v su tv : State} {i : Nat}
    (first : PairedIteration (base := base) s t u v i)
    (rest : ∃ events, events.length ≤ 450 * i ∧ LinkedExecution (imageAt base) u events su ∧ LinkedExecution (imageAt base) v events tv) :
    ∃ events, events.length ≤ 450 * (i + 1) ∧ LinkedExecution (imageAt base) s events su ∧ LinkedExecution (imageAt base) t events tv := by
  obtain ⟨a, aBound, one, two⟩ := first.path
  obtain ⟨b, bBound, three, four⟩ := rest
  have upper : (a ++ b).length ≤ 450 * (i + 1) := by rw [List.length_append, Nat.mul_add]; omega
  exact ⟨a ++ b, upper, one.append three, two.append four⟩

theorem loop_paired {base : Word} (s t : State) (index : Nat) (range : index < 255)
    (left : RoundResources base s) (right : RoundResources base t)
    (pcS : s.pc = powerBase base + 0x7c#64) (pcT : t.pc = powerBase base + 0x7c#64)
    (stack : s.sp = t.sp) (table : s.readReg64 .x20 = t.readReg64 .x20)
    (countS : s.readReg64 .x21 = BitVec.ofNat 64 index) (countT : t.readReg64 .x21 = BitVec.ofNat 64 index) :
    ∃ events, events.length ≤ 450 * (index + 1) ∧ LinkedExecution (imageAt base) s events (runRounds index s) ∧
      LinkedExecution (imageAt base) t events (runRounds index t) := by
  induction index generalizing s t with
  | zero =>
    simp only [runRounds]
    exact (paired_iteration ⟨0, by decide⟩ pcS pcT left right stack table countS countT).path
  | succ i ih =>
    let u := roundResult s (i + 1)
    let v := roundResult t (i + 1)
    have first := paired_iteration ⟨i + 1, range⟩ pcS pcT left right stack table countS countT
    have nextS : u.pc = powerBase base + 0x7c#64 := by
      simpa only [Nat.zero_lt_succ, if_true] using first.left.pc
    have nextT : v.pc = powerBase base + 0x7c#64 := by
      simpa only [Nat.zero_lt_succ, if_true] using first.right.pc
    have kS : u.readReg64 .x21 = BitVec.ofNat 64 i := first.left.counter (Nat.zero_lt_succ i)
    have kT : v.readReg64 .x21 = BitVec.ofNat 64 i := first.right.counter (Nat.zero_lt_succ i)
    have rest := ih u v (by omega) first.left.resources first.right.resources nextS nextT first.stack first.table kS kT
    change ∃ events, events.length ≤ 450 * ((i + 1) + 1) ∧ LinkedExecution (imageAt base) s events (runRounds i u) ∧
      LinkedExecution (imageAt base) t events (runRounds i v)
    exact compose (i := i + 1) first rest

end Crypto.Kzg.FrInverse.ARM64
