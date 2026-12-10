import Proofs.Ed25519Sub.RISCV64Memory
import Proofs.X25519Add.RISCV64Result

namespace Crypto.Ed25519.Sub.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Add (Word Words Words.bytes ofLE_words)
open Crypto.X25519.Add.RISCV64
  (scalar frame execute_append resultWords memoryWords writeWords flagValue)
open Crypto.Curve25519Sub (subLastBorrow38 subBorrow38 subLimbs last_borrow_agrees last_input_bound final_arithmetic)
open Crypto.Curve25519Sub.RISCV64 (fold fold_effect)
open Crypto.Reference.Curve25519Sub (RepresentsDifference foldedDifference_reference)
open Crypto.Poly1305.RISCV64 (execute add_flag)

private theorem sequence (s : CPU) :
    execute program s =
      execute (stores ++ [scalar (.addi 10 0 0) 2, scalar .ret 2]) (execute fold (execute fold (execute difference (execute loads s)))) := by
  simp only [program, List.append_assoc, execute_append]

private theorem stored_memory {s t : CPU} (same : s.mem = t.mem) (p : Addr) (w : Words) :
    writeWords s p w = writeWords t p w := by
  simp only [writeWords, same]

private theorem field_value (a b : Words) :
    RepresentsDifference a.bytes b.bytes (subBorrow38 (subBorrow38 (subLimbs a b))).1.bytes := by
  rw [RepresentsDifference, ofLE_words, ← last_borrow_agrees _ (last_input_bound _),
    final_arithmetic, ← ofLE_words a, ← ofLE_words b]
  exact (foldedDifference_reference a.bytes b.bytes).2

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem serial (s : CPU) :
    let a := memoryWords s (s.reg 10#5)
    let b := memoryWords s (s.reg 11#5)
    let answer := (subBorrow38 (subBorrow38 (subLimbs a b))).1
    let out := execute program s
    out.mem = writeWords s (s.reg 12#5) answer ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧ out.reg 10#5 = 0 ∧ RepresentsDifference a.bytes b.bytes answer.bytes := by
  let loaded := execute loads s
  let added := execute difference loaded
  let first := execute fold added
  let second := execute fold first
  let a := memoryWords s (s.reg 10#5)
  let b := memoryWords s (s.reg 11#5)
  let total := subLimbs a b
  let reduced := subBorrow38 total
  obtain ⟨readA, carry0, keepLoad⟩ := load_effect s
  obtain ⟨sumValue, keepSum⟩ := difference_effect loaded carry0
  have argB : loaded.reg 11#5 = s.reg 11#5 := keepLoad.2 _ (by decide)
  have mem : loaded.mem = s.mem := keepLoad.1
  have bValue : memoryWords loaded (loaded.reg 11#5) = b := by
    calc
      memoryWords loaded (loaded.reg 11#5) = memoryWords loaded (s.reg 11#5) :=
        congrArg (memoryWords loaded) argB
      _ = b := by
        unfold b memoryWords
        rw [mem]
  let encodedResult (p : Words × Bool) : Words × Word := (p.1, flagValue p.2)
  have rawSum : (resultWords added, added.reg 29#5) =
      encodedResult (subLimbs (resultWords loaded) (memoryWords loaded (loaded.reg 11#5))) := sumValue
  have inputSum : subLimbs (resultWords loaded) (memoryWords loaded (loaded.reg 11#5)) = total :=
    congrArg₂ subLimbs readA bValue
  have sumResult : (resultWords added, added.reg 29#5) = encodedResult total :=
    rawSum.trans (congrArg encodedResult inputSum)
  have summedWords : resultWords added = total.1 := congrArg Prod.fst sumResult
  have summedCarry : added.reg 29#5 = flagValue total.2 := congrArg Prod.snd sumResult
  obtain ⟨one, keepOne⟩ := fold_effect added total.2 summedCarry
  have rawFold : (resultWords first, first.reg 29#5) =
      encodedResult (subBorrow38 (resultWords added, total.2)) := one
  have foldInput : (resultWords added, total.2) = total :=
    (congrArg (fun w => (w, total.2)) summedWords).trans Prod.mk.eta
  have foldResult : (resultWords first, first.reg 29#5) = encodedResult reduced :=
    rawFold.trans (congrArg (fun p => encodedResult (subBorrow38 p)) foldInput)
  have foldedWords : resultWords first = reduced.1 := congrArg Prod.fst foldResult
  have foldedCarry : first.reg 29#5 = flagValue reduced.2 := congrArg Prod.snd foldResult
  obtain ⟨two, keepTwo⟩ := fold_effect first reduced.2 foldedCarry
  have two : (resultWords second, second.reg 29#5) =
      encodedResult (subBorrow38 (resultWords first, reduced.2)) := two
  have lastInput : (resultWords first, reduced.2) = reduced :=
    (congrArg (fun w => (w, reduced.2)) foldedWords).trans Prod.mk.eta
  have lastResult : (resultWords second, second.reg 29#5) = encodedResult (subBorrow38 reduced) :=
    two.trans (congrArg (fun p => encodedResult (subBorrow38 p)) lastInput)
  have written : resultWords second = (subBorrow38 reduced).1 := congrArg Prod.fst lastResult
  obtain ⟨store, ret, status⟩ := stores_effect second
  have memLive : second.mem = s.mem := keepTwo.1.trans (keepOne.1.trans (keepSum.1.trans keepLoad.1))
  have kept (r : Reg) (h₀ : r ∉ [5, 6, 13, 14, 15, 16, 29])
      (h₁ : r ∉ [5, 7, 10, 13, 14, 15, 16, 29]) : second.reg r = s.reg r :=
    (keepTwo.2 r h₀).trans ((keepOne.2 r h₀).trans ((keepSum.2 r h₁).trans (keepLoad.2 r (fun hit => h₀ (List.mem_append_right [5, 6] hit)))))
  dsimp only
  rw [sequence s]
  have toDest : second.reg 12#5 = s.reg 12#5 := kept 12 (by decide) (by decide)
  have toLink : second.reg 1#5 = s.reg 1#5 := kept 1 (by decide) (by decide)
  refine ⟨?_, ret.trans (congrArg (fun pc : Addr => pc &&& ~~~(1#64)) toLink), status, ?_⟩
  · have stored := congrArg₂ (writeWords second) toDest written
    exact store.trans (stored.trans (stored_memory memLive _ _))
  · exact field_value a b

end Crypto.Ed25519.Sub.RISCV64

#print axioms Crypto.Ed25519.Sub.RISCV64.serial
