import Proofs.BlsG1Neg.RISCV64CopyLoop
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (DataGrants Op Replay execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: tail, s => op.accesses s :: observations tail (op.step s)

theorem replay_observes {base : Addr} {bytes : List (Array UInt8)} {s out : CPU}
    {code : List Op} {events : List (List Access)} (replay : Replay bytes base s code events out) :
    events = observations code s := by
  induction replay with
  | nil => rfl
  | step _ _ _ ih => rw [observations, ih]

theorem observations_append (one other : List Op) (s : CPU) :
    observations (one ++ other) s = observations one s ++ observations other (execute one s) := by
  induction one generalizing s with
  | nil => rfl
  | cons op tail ih => exact congrArg (op.accesses s :: ·) (ih (op.step s))

private theorem data_access {i : Op} {s : CPU} {a : Access}
    (seen : a ∈ (i.accesses s).drop 1) : a.isData = true := by
  cases i with
  | core i =>
    cases i with
    | core i =>
      cases i with
      | scalar inst =>
        cases inst with
        | mk op width =>
          cases op <;> simp_all [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.HMACSHA256.RISCV64.Op.accesses,
            Crypto.RISCV64.Op.accesses, Access.isData]
      | _ => simp_all [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]
    | _ => simp_all [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses]
  | _ => simp_all [Op.accesses]

theorem data_grants_of_observations (code : List Op) (s : CPU)
    (known : ∀ e ∈ observations code s, ∀ a ∈ e, a.isData = true → a.permitted s.mem = true) :
    DataGrants code s := by
  induction code generalizing s with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨List.all_eq_true.mpr ?_, ih _ ?_⟩
    · intro a ha
      exact known _ List.mem_cons_self a (List.mem_of_mem_drop ha) (data_access ha)
    · intro e he a ha kind
      have grant := known e (List.mem_cons_of_mem _ he) a ha kind
      cases a with
      | fetch => cases kind
      | read address width =>
        have parts := Bool.and_eq_true_iff.mp grant
        exact Bool.and_eq_true_iff.mpr ⟨parts.1, (op.memory_grants s address width.bytes).2 parts.2⟩
      | write address width =>
        have parts := Bool.and_eq_true_iff.mp grant
        exact Bool.and_eq_true_iff.mpr ⟨parts.1, (op.memory_grants s address width.bytes).1.trans parts.2⟩

def copyEvents (pc src dst : Addr) : List (List Access) :=
  [[.fetch pc 4, .read src .double],
   [.fetch (pc + 4#64) 4, .write dst .double],
   [.fetch (pc + 8#64) 2], [.fetch (pc + 10#64) 2], [.fetch (pc + 12#64) 2], [.fetch (pc + 14#64) 4]]

set_option maxRecDepth 8192 in
theorem copy_word_events (s : CPU) :
    observations copyWord s = copyEvents s.pc (s.reg 29#5) (s.reg 30#5) := by
  simp (config := {decide := true}) [copyWord, observations, copyEvents, Op.accesses, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.store, BitVec.add_assoc]

def copyEventsSeries (pc src dst : Addr) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyEvents pc src dst ++ copyEventsSeries pc (src + 8#64) (dst + 8#64) n

theorem copy_trace (n : Nat) (s : CPU) (fits : n < 2 ^ 64)
    (count : s.reg 7#5 = BitVec.ofNat 64 n) :
    observations (copyIterations n) s = copyEventsSeries s.pc (s.reg 29#5) (s.reg 30#5) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := execute copyWord s
    obtain ⟨_, source, dest, counter, pc⟩ := copy_word_effect s
    have remaining : next.reg 7#5 = BitVec.ofNat 64 n := by
      rw [show next.reg 7#5 = _ from counter, count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    rw [copyIterations, observations_append, copy_word_events, copyEventsSeries, ih next (by omega) remaining,
      source, dest]
    by_cases last : n = 0
    · subst n
      rfl
    · have again : s.reg 7#5 ≠ 1#64 := by
        intro one
        have value := congrArg BitVec.toNat (count.symm.trans one)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at value
        exact last (by omega)
      rw [show next.pc = _ from pc, if_neg again]

end Crypto.BlsG1Neg.RISCV64
