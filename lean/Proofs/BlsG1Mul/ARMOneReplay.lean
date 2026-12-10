import Proofs.BlsG1Mul.ARMOne
import Proofs.BlsG1Mul.ARMReplay

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsG1Neg.ARM64 (pairCode copiedPairs copyPairState copy_pairs pair_frame WordGrants)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem copies_frame (n : Nat) (s : State) :
    (copiedPairs n s).sp = s.sp ∧ (copiedPairs n s).status = s.status ∧
      (copiedPairs n s).pc = s.pc + BitVec.ofNat 64 (8*n) := by
  induction n generalizing s with
  | zero => simp [copiedPairs]
  | succ n ih =>
    have pair := pair_frame s
    have rest := ih (copyPairState s)
    simp only [copiedPairs]
    refine ⟨rest.1.trans pair.1, rest.2.1.trans pair.2.1, ?_⟩
    rw [rest.2.2, pair.2.2, Nat.mul_succ, BitVec.ofNat_add]
    simp only [BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm _ _

theorem one_frame (s : State) (delta : BitVec 64) (off : BitVec 12)
    (grants : WordGrants s.mem (pool s delta) (destination s off) 6) :
    let out := runDecoded (oneCode delta off) s
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 36#64 := by
  have start := one_start s delta off
  let t := oneStarted s delta off
  have tg : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) 6 := by
    rw [start.mem, start.pool, start.destination]
    exact grants
  rw [oneCode, run_append]
  change (runDecoded (pairCode 3) t).sp = s.sp ∧
    (runDecoded (pairCode 3) t).status = s.status ∧ (runDecoded (pairCode 3) t).pc = s.pc + 36#64
  rw [copy_pairs 3 t tg]
  have f := copies_frame 3 t
  refine ⟨f.1.trans start.stack, f.2.1.trans start.status, ?_⟩
  rw [f.2.2, start.pc, BitVec.add_assoc]
  rfl

theorem one_replay {base : BitVec 64} {s : State} {off : Nat} {delta : BitVec 64} {dst : BitVec 12}
    (checked : Crypto.Poly1305.ARM64.checkStraightLine program off (oneCode delta dst) = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (grants : WordGrants s.mem (pool s delta) (destination s dst) 6) :
    LinkedExecution base s (decodedEvents (oneCode delta dst) s) (runDecoded (oneCode delta dst) s) := by
  exact fragment checked pc loaded ((one_frame s delta dst grants).2.1.trans live)

#print axioms one_frame
#print axioms one_replay
end Crypto.BlsG1Mul.ARM64
