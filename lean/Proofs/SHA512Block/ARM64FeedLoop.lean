import Proofs.SHA512Block.ARM64FeedForward

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells
  writeWords_canRead writeWords_canWrite)
open Crypto.Reference.SHA512Block (State Block Word compress messageSchedule roundConstant)

def feedRun (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded (feedPair n) (feedRun s n)

structure FeedProgress (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (hashAddress s) (digestSum s) (2 * n)
  hashPtr : hashAddress out = hashAddress s
  status : out.status = s.status
  counter : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp
  pc : out.pc = s.pc + BitVec.ofNat 64 (16 * n)
  remaining : ∀ i : Fin 8, 2 * n ≤ i.val → hashValue out i.val = hashValue s i.val

private theorem feedProgress_access (s out : Arm64.State) (n : Nat) (ready : FeedAccess s)
    (prior : FeedProgress s out n) : FeedAccess out := by
  constructor
  · intro i
    rw [prior.memory, prior.hashPtr]
    exact writeWords_canRead _ _ _ _ _ _ (ready.read i)
  · intro i
    rw [prior.memory, prior.hashPtr, writeWords_canWrite]
    exact ready.write i

private theorem feedProgress_unwritten (s out : Arm64.State) (n : Nat) (prior : FeedProgress s out n)
    (i : Fin 8) (remaining : 2 * n ≤ i.val) : digestSum out i.val = digestSum s i.val := by
  have untouched : digestWord out i.val = digestWord s i.val := by
    unfold digestWord
    rw [prior.memory, prior.hashPtr]
    apply read64_eq_of_cells
    intro j
    apply writeWords_outside
    have ji := j.isLt
    have ii := i.isLt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * i.val + j.val < 2^64)]
    omega
  rw [digestSum, digestSum, untouched, prior.remaining i remaining]

attribute [local irreducible] feedPair

set_option maxRecDepth 8192 in
theorem feedRun_effect (s : Arm64.State) (ready : FeedAccess s) (n : Nat) (bound : n ≤ 4) :
    FeedProgress s (feedRun s n) n := by
  induction n with
  | zero => refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩; simp [feedRun]
  | succ n ih =>
    let mid := feedRun s n
    let i : Fin 4 := ⟨n, by omega⟩
    have prior := ih (by omega)
    have next := feedPair_effect mid (feedProgress_access s mid n ready prior) i
    change FeedProgress s (runDecoded (feedPair n) mid) (n + 1)
    refine ⟨?_, next.hashPtr.trans prior.hashPtr, next.status.trans prior.status, next.counter.trans prior.counter,
      next.stack.trans prior.stack, ?_, ?_⟩
    · let a : Fin 8 := ⟨2 * n, by omega⟩
      let b : Fin 8 := ⟨2 * n + 1, by omega⟩
      have lo : digestSum mid (2 * n) = _ := feedProgress_unwritten s mid n prior a (by rfl)
      have hi : digestSum mid (2 * n + 1) = _ := feedProgress_unwritten s mid n prior b (by dsimp [b]; omega)
      have updated : (runDecoded (feedPair n) mid).mem = _ := next.memory
      rw [updated, lo, hi, show hashAddress mid = _ from prior.hashPtr, show mid.mem = _ from prior.memory]
      rw [Nat.mul_succ]
      change ((writeWords s.mem (hashAddress s) (digestSum s) (2 * n)).write64
        (hashAddress s + BitVec.ofNat 64 (16 * n)) (digestSum s (2 * n))).write64
        (hashAddress s + BitVec.ofNat 64 (16 * n + 8)) (digestSum s (2 * n + 1)) = _
      rw [show 16 * n = 8 * (2 * n) by omega, show 8 * (2 * n) + 8 = 8 * (2 * n + 1) by omega]
      rfl
    · rw [next.pc, show mid.pc = _ from prior.pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · intro j tail
      exact (next.preserved j (by dsimp [i]; omega) (by dsimp [i]; omega)).trans
        (prior.remaining j (by omega))

def inputHash (s : Arm64.State) : State :=
  ⟨digestWord s 0, digestWord s 1, digestWord s 2, digestWord s 3,
   digestWord s 4, digestWord s 5, digestWord s 6, digestWord s 7⟩

theorem feedRun_words (s : Arm64.State) (ready : FeedAccess s) (i : Fin 8) :
    (feedRun s 4).mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) =
      ((inputHash s).addWords (workingState s)).words.get i := by
  rw [(feedRun_effect s ready 4 (by decide)).memory, writeWords_word _ _ _ 8 i.val i.isLt (by decide)]
  fin_cases i <;> rfl

private theorem feedHash_same (s t : Arm64.State) (same : hashAddress t = hashAddress s)
    (memory : t.mem = s.mem) : inputHash t = inputHash s := by
  simp [inputHash, digestWord, memory, same]

private theorem feedAccess_stable (s t : Arm64.State) (same : hashAddress t = hashAddress s)
    (memory : t.mem = s.mem) (access : FeedAccess s) : FeedAccess t := by
  constructor
  · intro i
    rw [same, memory]
    exact access.read i
  · intro i
    rw [same, memory]
    exact access.write i

private theorem digest_transport (s t : Arm64.State) (block : Block) (access : FeedAccess s)
    (same : hashAddress t = hashAddress s) (memory : t.mem = s.mem)
    (fips : (inputHash s).addWords (workingState t) = compress block (inputHash s)) (i : Fin 8) :
    (feedRun t 4).mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) =
      (compress block (inputHash s)).words.get i := by
  rw [← same, feedRun_words t (feedAccess_stable s t same memory access), feedHash_same s t same memory, fips]

private theorem sourceInitial (a b mixed : State) (block : Block) (anchor : a = b)
    (fips : a.addWords mixed = compress block a) : b.addWords mixed = compress block b := by
  subst b
  exact fips

attribute [local irreducible] runGroups feedRun compress

theorem digestAfterRounds (s : Arm64.State) (block : Block)
    (roundsAccess : RoundsReadAccess s) (feedAccess : FeedAccess s) (counter : s.readReg64 .x15 = 10#64)
    (schedule : ∀ i : Fin 80, s.mem.read64 (s.readReg64 .x4 + BitVec.ofNat 64 (8 * i.val)) =
      (messageSchedule block)[i.val]!)
    (table : ∀ i : Fin 80, s.mem.read64 (s.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val)) =
      roundConstant i)
    (loaded : workingState s = inputHash s) (i : Fin 8) :
    (feedRun (runGroups s 10) 4).mem.read64 (hashAddress s + BitVec.ofNat 64 (8 * i.val)) =
      (compress block (inputHash s)).words.get i := by
  have progress := runGroups_effect s roundsAccess counter 10 (by decide)
  have round := eighty_rounds_reference s block roundsAccess counter schedule table
  exact digest_transport s (runGroups s 10) block feedAccess progress.context progress.memory
    (sourceInitial _ _ _ block loaded round) i

end Crypto.SHA512Block.ARM64
