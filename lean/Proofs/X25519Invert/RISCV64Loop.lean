import Proofs.X25519Invert.RISCV64Round

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Access)

def runLoop : (i : Nat) → i < 255 → CPU → CPU
  | 0, fits, s => runRound s ⟨0, fits⟩
  | n + 1, fits, s => runLoop n (by omega) (runRound s ⟨n + 1, fits⟩)

def loopEvents : (i : Nat) → i < 255 → CPU → List (List Access)
  | 0, fits, s => roundEvents s ⟨0, fits⟩
  | n + 1, fits, s => roundEvents s ⟨n + 1, fits⟩ ++ loopEvents n (by omega) (runRound s ⟨n + 1, fits⟩)

theorem loop_execution {base : Addr} (s : CPU) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x44#64) (index : s.reg 18#5 = BitVec.ofNat 64 n)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s)
    (table : TableLoaded base s.mem) (aligned : base.toNat % 8 = 0) (grants : StackGrants s) :
    LinkedReplay base s (loopEvents n fits s) (runLoop n fits s) ∧ (runLoop n fits s).pc = base + 0x7e#64 ∧
      StackGrants (runLoop n fits s) ∧ BodyFrame s (runLoop n fits s) := by
  induction n generalizing s with
  | zero =>
    have round := round_replay s ⟨0, fits⟩ pc index code rights table aligned grants
    exact ⟨round.path, by simpa using round.pc, round.grants, round.frame⟩
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have round := round_replay s i pc index code rights table aligned grants
    have first := round.path
    have counter : (runRound s i).reg 18#5 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨remaining, done, intact, frame⟩ := ih _ (by omega) (by simpa [i] using round.pc) counter
      (first.keeps_code code) (first.keeps_code_rights rights) (first.keeps_table table) round.grants
    exact ⟨first.append remaining, done, intact, round.frame.trans frame⟩

theorem loop_replay {base : Addr} (s : CPU) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x44#64) (index : s.reg 18#5 = BitVec.ofNat 64 n)
    (code : LinkedCodeLoaded base s.mem) (rights : CodeRights base s)
    (table : TableLoaded base s.mem) (aligned : base.toNat % 8 = 0) (grants : StackGrants s) :
    (∃ events, LinkedReplay base s events (runLoop n fits s)) ∧ (runLoop n fits s).pc = base + 0x7e#64 := by
  have path := loop_execution s n fits pc index code rights table aligned grants
  exact ⟨⟨_, path.1⟩, path.2.1⟩

end Crypto.X25519.Invert.RISCV64
