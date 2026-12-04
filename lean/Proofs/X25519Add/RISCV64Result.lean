import Proofs.X25519Add.RISCV64Fold

namespace Crypto.X25519.Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.RISCV64 (execute add_flag)

private theorem sequence (s : CPU) :
    execute program s =
      execute (stores ++ [scalar .ret 2]) (execute fold (execute fold (execute sum (execute loads s)))) := by
  simp only [program, List.append_assoc, execute_append]

private theorem stored_memory {s t : CPU} (same : s.mem = t.mem) (p : Addr) (w : Words) :
    writeWords s p w = writeWords t p w := by
  simp only [writeWords, same]

private theorem field_value (a b : Words) :
    RepresentsSum a.bytes b.bytes (addCarry38 (addCarry38 (addLimbs a b))).1.bytes := by
  unfold RepresentsSum sumReference
  rw [ofLE_words, ofLE_words, ofLE_words]
  exact final_full_folds a b

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem serial (s : CPU) :
    let a := memoryWords s (s.reg 11#5)
    let b := memoryWords s (s.reg 12#5)
    let answer := (addCarry38 (addCarry38 (addLimbs a b))).1
    let out := execute program s
    out.mem = writeWords s (s.reg 10#5) answer ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ RepresentsSum a.bytes b.bytes answer.bytes := by
  let loaded := execute loads s
  let added := execute sum loaded
  let first := execute fold added
  let second := execute fold first
  let a := memoryWords s (s.reg 11#5)
  let b := memoryWords s (s.reg 12#5)
  let total := addLimbs a b
  let reduced := addCarry38 total
  obtain ⟨readA, carry0, keepLoad⟩ := load_effect s
  obtain ⟨sumValue, keepSum⟩ := sum_effect loaded carry0
  have argB : loaded.reg 12#5 = s.reg 12#5 := keepLoad.2 _ (by decide)
  have mem : loaded.mem = s.mem := keepLoad.1
  have bValue : memoryWords loaded (loaded.reg 12#5) = b := by
    calc
      memoryWords loaded (loaded.reg 12#5) = memoryWords loaded (s.reg 12#5) :=
        congrArg (memoryWords loaded) argB
      _ = b := by
        unfold b memoryWords
        rw [mem]
  let encodedResult (p : Words × Bool) : Words × Word := (p.1, flagValue p.2)
  have rawSum : (resultWords added, added.reg 29#5) =
      encodedResult (addLimbs (resultWords loaded) (memoryWords loaded (loaded.reg 12#5))) := sumValue
  have inputSum : addLimbs (resultWords loaded) (memoryWords loaded (loaded.reg 12#5)) = total :=
    congrArg₂ addLimbs readA bValue
  have sumResult : (resultWords added, added.reg 29#5) = encodedResult total :=
    rawSum.trans (congrArg encodedResult inputSum)
  have summedWords : resultWords added = total.1 := congrArg Prod.fst sumResult
  have summedCarry : added.reg 29#5 = flagValue total.2 := congrArg Prod.snd sumResult
  obtain ⟨one, keepOne⟩ := fold_effect added total.2 summedCarry
  have rawFold : (resultWords first, first.reg 29#5) =
      encodedResult (addCarry38 (resultWords added, total.2)) := one
  have foldInput : (resultWords added, total.2) = total :=
    (congrArg (fun w => (w, total.2)) summedWords).trans Prod.mk.eta
  have foldResult : (resultWords first, first.reg 29#5) = encodedResult reduced :=
    rawFold.trans (congrArg (fun p => encodedResult (addCarry38 p)) foldInput)
  have foldedWords : resultWords first = reduced.1 := congrArg Prod.fst foldResult
  have foldedCarry : first.reg 29#5 = flagValue reduced.2 := congrArg Prod.snd foldResult
  obtain ⟨two, keepTwo⟩ := fold_effect first reduced.2 foldedCarry
  have two : (resultWords second, second.reg 29#5) =
      encodedResult (addCarry38 (resultWords first, reduced.2)) := two
  have lastInput : (resultWords first, reduced.2) = reduced :=
    (congrArg (fun w => (w, reduced.2)) foldedWords).trans Prod.mk.eta
  have lastResult : (resultWords second, second.reg 29#5) = encodedResult (addCarry38 reduced) :=
    two.trans (congrArg (fun p => encodedResult (addCarry38 p)) lastInput)
  have written : resultWords second = (addCarry38 reduced).1 := congrArg Prod.fst lastResult
  obtain ⟨store, ret⟩ := stores_effect second
  have memLive : second.mem = s.mem := keepTwo.1.trans (keepOne.1.trans (keepSum.1.trans keepLoad.1))
  have kept (r : Reg) (h₀ : r ∉ [13, 14, 15, 16, 29])
      (h₁ : r ∉ [5, 7, 13, 14, 15, 16, 29]) : second.reg r = s.reg r :=
    (keepTwo.2 r h₀).trans ((keepOne.2 r h₀).trans ((keepSum.2 r h₁).trans (keepLoad.2 r h₀)))
  dsimp only
  rw [sequence s]
  have toDest : second.reg 10#5 = s.reg 10#5 := kept 10 (by decide) (by decide)
  have toLink : second.reg 1#5 = s.reg 1#5 := kept 1 (by decide) (by decide)
  refine ⟨?_, ret.trans (congrArg (fun pc : Addr => pc &&& ~~~(1#64)) toLink), ?_⟩
  · have stored := congrArg₂ (writeWords second) toDest written
    exact store.trans (stored.trans (stored_memory memLive _ _))
  · exact field_value a b

end Crypto.X25519.Add.RISCV64

#print axioms Crypto.X25519.Add.RISCV64.serial
