import Proofs.SHA512Block.X86RoundLoop

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (DataState project)
open Crypto.Reference.SHA512Block (State Block round compress messageSchedule roundConstant)

private def memoryRound (s : DataState) (state : State) (i : Nat) : State :=
  let off := BitVec.ofNat 64 (8 * i)
  round (s.mem.readSize .q (s.regs.get .rsp + off))
    (s.mem.readSize .q (s.regs.get .rcx + off)) state

private def memoryPrefix (s : DataState) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => memoryRound s (memoryPrefix s initial n) n

private theorem memoryPrefix_fold (s : DataState) (initial : State) (n : Nat) :
    memoryPrefix s initial n =
      (List.finRange n).foldl (fun state i => memoryRound s state i.val) initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.foldl_cons,
      List.foldl_nil, Fin.val_castSucc, Fin.val_last, ← ih]
    rfl

private theorem groupPrefix (s : DataState) (initial : State) (start n : Nat) :
    let cursor := {s with regs := s.regs.set .rbp (BitVec.ofNat 64 (8 * start))}
    eightRoundRef cursor (memoryPrefix s initial (8 * start)) n =
      memoryPrefix s initial (8 * start + n) := by
  induction n with
  | zero => simp [eightRoundRef]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [eightRoundRef, ih, Nat.add_succ, memoryPrefix]
    have offset : BitVec.ofNat 64 (8 * start) * 8#64 + BitVec.ofNat 64 (8 * n) =
        BitVec.ofNat 64 (8 * (8 * start + n)) := by
      rw [Nat.mul_add, BitVec.ofNat_add]
      congr 1
      rw [Nat.mul_comm 8 (8 * start)]
      exact (BitVec.ofNat_mul (8 * start) 8).symm
    simp only [indexedWord, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rcx), BitVec.add_assoc, memoryRound]
    erw [offset]

private theorem groupReference_prefix (s : DataState) (initial : State) (n : Nat) :
    groupReference s initial n = memoryPrefix s initial (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [groupReference, ih, Nat.mul_succ]; exact groupPrefix s initial n 8

theorem eighty_rounds_reference (s : Cpu) (block : Block) (live : s.ms = none)
    (index : s.regs.get .rbp = 0#64) (entryPC : canonical s.rip = true)
    (schedule : ∀ i : Fin 80, s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
      (messageSchedule block)[i.val]!)
    (table : ∀ i : Fin 80, s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) =
      roundConstant i) :
    (workingState (project s)).addWords (workingState (project (runGroups s 10))) =
      compress block (workingState (project s)) := by
  rw [(runGroups_effect s live index entryPC 10 (by decide)).working, groupReference_prefix,
    memoryPrefix_fold]
  have one : (fun state (i : Fin 80) => memoryRound (project s) state i.val) =
      (fun state i => round (messageSchedule block)[i.val]! (roundConstant i) state) := by
    funext state i
    unfold memoryRound
    change round (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (8 * i.val)))
      (s.mem.readSize .q (s.regs.get .rcx + BitVec.ofNat 64 (8 * i.val))) state = _
    rw [schedule i, table i]
  exact congrArg ((workingState (project s)).addWords)
    (congrArg (fun f => (List.finRange 80).foldl f (workingState (project s))) one)

end Crypto.SHA512Block.X86_64
