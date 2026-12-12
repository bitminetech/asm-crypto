import Proofs.Ed25519PointDecode.RISCV64FieldStore
namespace Crypto.Ed25519.PointDecode.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open PointEncode (Encoding)

def prefixPC (n : Nat) : Nat :=
  if h : n < 18 then (stageAt ⟨n, Nat.lt_trans h (by decide)⟩).startPC else 292

def prefixFields (initial : Fields Encoding) (n : Nat) : Fields Encoding :=
  (candidateStages.toList.take n).foldl (fun fields stage => stage.eval fieldOperations fields 0) initial

set_option maxRecDepth 16000 in
theorem prefixPC_return :
    ∀ j : Fin 18, let i : Fin candidateStages.size := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩
      (stageAt i).callPC + 4 = prefixPC (j.val + 1) := by decide +kernel

theorem prefixFields_next (initial : Fields Encoding) {n : Nat} (fit : n < 18) :
    prefixFields initial (n + 1) =
      (stageAt ⟨n, Nat.lt_trans fit (by decide)⟩).eval fieldOperations (prefixFields initial n) 0 := by
  have inside : n < candidateStages.toList.length := Nat.lt_trans fit (by decide)
  unfold prefixFields
  rw [List.take_succ_eq_append_getElem inside, List.foldl_append]
  have stage : candidateStages.toList[n] = stageAt ⟨n, Nat.lt_trans fit (by decide)⟩ := by
    unfold stageAt
    rw [Array.getElem_toList]
    rfl
  rw [stage]
  rfl

structure PrefixState (base : Addr) (s : CPU) (initial : Fields Encoding) (n : Nat) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (prefixPC n)
  store : FieldStore base s (prefixFields initial n)

set_option maxRecDepth 16000 in
theorem PrefixState.advance {base : Addr} {root : BorrowScope} {s out : CPU} {initial : Fields Encoding}
    {events : List (List Access)} {n : Nat} (fit : n < 18)
    (state : PrefixState base s initial n)
    (placement : PrefixFieldPlacement base s) (scratch : PowerScratch base s)
    (step : FieldStageRun base root ⟨n, Nat.lt_trans fit (by decide)⟩ s out events) :
    PrefixState base out initial (n + 1) := by
  have pc := state.pc
  rw [prefixPC, dif_pos fit] at pc
  refine ⟨?_, ?_⟩
  · exact step.pc.trans (congrArg (fun n => base + BitVec.ofNat 64 n) (prefixPC_return ⟨n, fit⟩))
  · rw [prefixFields_next initial fit]
    exact state.store.update (.inl (Nat.lt_trans fit (by decide : 18 < 19))) pc placement scratch step

end Crypto.Ed25519.PointDecode.RISCV64
