import Proofs.BlsG1Add.ARMSelectorIteration

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)

structure SelectionRights (s : State) : Prop where
  sourceValid : ∀ c : Candidate, (copiedRegion (c.address s) 18).Valid
  outputValid : (copiedRegion (destination s) 18).Valid
  aliases : ∀ c : Candidate, destination s = c.address s ∨
    (copiedRegion (destination s) 18).Disjoint (copiedRegion (c.address s) 18)
  inputRead : ∀ (c : Candidate) (i : Fin 18),
    s.mem.canRead (c.address s + BitVec.ofNat 64 (8*i.val)) 8 = true
  outputWrite : ∀ i : Fin 18, s.mem.canWrite (destination s + BitVec.ofNat 64 (8*i.val)) 8 = true

def selectionMemory (s : State) (words : Nat) : Arm64.Memory :=
  writeWords s.mem (destination s)
    (fun i => s.mem.read64 ((selectedCandidate s).address s + BitVec.ofNat 64 (8*i))) words

def selectLoop (s : State) : Nat → State
  | 0 => s
  | k+1 => iteration (selectLoop s k)

structure LoopFacts (s t : State) (n : Nat) : Prop where
  memory : t.mem = selectionMemory s (2*n)
  candidates : ∀ which : Candidate, which.address t = which.address s + BitVec.ofNat 64 (16*n)
  target : destination t = destination s + BitVec.ofNat 64 (16*n)
  pc : t.pc = if n = 9 then s.pc + 80#64 else s.pc
  sp : t.sp = s.sp
  counter : t.readReg64 .x12 = BitVec.ofNat 64 (9-n)
  choice : selectedCandidate t = selectedCandidate s
  ret : t.readReg64 .lr = s.readReg64 .lr
  live : t.status = s.status

theorem loop_rights {s t : State} {n : Nat} (grants : SelectionRights s)
    (past : LoopFacts s t n) (fits : n < 9) : IterationRights t := by
  have low : 2*n < 18 := by omega
  have high : 2*n+1 < 18 := by omega
  have lowOff : 8*(2*n) = 16*n := by omega
  have highOff : 8*(2*n+1) = 16*n+8 := by omega
  have rd (c : Candidate) (i : Fin 18) : t.mem.canRead (c.address s + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    rw [past.memory, selectionMemory]
    exact writeWords_canRead _ _ _ _ _ _ (grants.inputRead c i)
  have wr (i : Fin 18) : t.mem.canWrite (destination s + BitVec.ofNat 64 (8*i.val)) 8 = true := by
    rw [past.memory, selectionMemory, writeWords_canWrite]
    exact grants.outputWrite i
  refine ⟨fun c => ?_, ?_⟩
  · have lo := rd c ⟨2*n, low⟩
    have hi := rd c ⟨2*n+1, high⟩
    simp only [lowOff, highOff, BitVec.ofNat_add, ← BitVec.add_assoc] at lo hi
    exact ⟨past.candidates c ▸ lo, past.candidates c ▸ hi⟩
  · have lo := wr ⟨2*n, low⟩
    have hi := wr ⟨2*n+1, high⟩
    simp only [lowOff, highOff, BitVec.ofNat_add, ← BitVec.add_assoc] at lo hi
    exact ⟨past.target ▸ lo, past.target ▸ hi⟩

theorem selection_loop (s : State) (rights : SelectionRights s) (counter : s.readReg64 .x12 = 9#64)
    (n : Nat) (bound : n ≤ 9) : LoopFacts s (selectLoop s n) n := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, rfl, rfl, counter, rfl, rfl, rfl⟩ <;> simp [selectLoop]
  | succ k ih =>
    let t := selectLoop s k
    have past : LoopFacts s t k := ih (by omega)
    have step := iteration_effect t (loop_rights rights past (by omega))
    have later (i : Nat) (future : 2*k ≤ i) (fits : i < 18) :
        t.mem.read64 ((selectedCandidate s).address s + BitVec.ofNat 64 (8*i)) =
          s.mem.read64 ((selectedCandidate s).address s + BitVec.ofNat 64 (8*i)) := by
      rw [past.memory, selectionMemory]
      exact later_read _ _ _ _ _ _ _ rights.outputValid (rights.sourceValid _)
        (rights.aliases _) future fits
    change LoopFacts s (iteration t) (k+1)
    refine ⟨?_, ?_, ?_, ?_, step.sp.trans past.sp, ?_, step.choice.trans past.choice,
      step.ret.trans past.ret, step.live.trans past.live⟩
    · rw [step.memory, select_word, select_word, past.choice, past.candidates, past.target]
      simp only [BitVec.add_zero, BitVec.add_assoc]
      rw [show 16*k = 8*(2*k) by omega, ← BitVec.ofNat_add,
        show 8*(2*k)+8 = 8*(2*k+1) by omega, later _ (by omega) (by omega), later _ (by omega) (by omega),
        past.memory]
      unfold selectionMemory
      rw [show 2*(k+1) = (2*k+1)+1 by omega, writeWords, writeWords]
    · intro c
      rw [step.candidates, past.candidates, BitVec.add_assoc,
        show 16#64 = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
      congr 2
    · rw [step.target, past.target, BitVec.add_assoc,
        show 16#64 = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
      congr 2
    · have early : k ≠ 9 := by omega
      have final : BitVec.ofNat 64 (9-k) = 1#64 ↔ k+1 = 9 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change 9-k = 1 ↔ k+1 = 9
        omega
      rw [step.pc, past.pc, if_neg early, past.counter]
      simp only [final]
    · rw [step.counter, past.counter]
      apply BitVec.eq_of_toNat_eq
      have lo : 9-k < 2^64 := by omega
      have hi : 9-(k+1) < 2^64 := by omega
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt hi]
      change (2^64 - 1 + (9-k)) % 2^64 = 9-(k+1)
      rw [show 2^64 - 1 + (9-k) = 9-(k+1) + 2^64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]

end Crypto.BlsG1Add.ARM64
