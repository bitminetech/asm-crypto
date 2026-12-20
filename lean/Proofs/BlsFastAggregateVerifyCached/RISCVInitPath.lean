import Proofs.BlsFastAggregateVerifyCached.RISCVSeed
import Proofs.BlsCoreVerifyPoint.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents cycle_effect prefix_facts Grants
  word_copy_grants copyCycle)
theorem Replay.granted {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Replay base s events t) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.permitted_after s a allowed)

theorem block_linked {base : Addr} {off : Nat} (check : checkFragment off copyCycle = true) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (count : s.reg 7#5 = BitVec.ofNat 64 6) (rights : Grants s 6)
    (n : Nat) (bound : n ≤ 6) : Replay base s (cycleEvents s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := path.keeps_code image entry
    have h := prefix_facts .one s count n (show n ≤ 6 by omega)
    have here : (copyPrefix s n).pc = base + BitVec.ofNat 64 off := by
      rw [h.pc,if_pos (show n < Crypto.BlsCoreVerifyPoint.RISCV64.Chunk.one.words from bound),BitVec.add_zero,pc]
    obtain ⟨rd,wr⟩ := rights n bound
    have data := word_copy_grants (copyPrefix s n) (by rw [h.source];exact path.granted _ rd)
      (by rw [h.dest];exact path.granted _ wr)
    rw [cycleEvents,cycle_effect]
    exact path.append (fragment_replay check here ready code data)


open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations_length)
def zeroEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => zeroEvents s n ++ observations zeroRound (zeroPrefix s n)

theorem zero_length (s : CPU) (n : Nat) : (zeroEvents s n).length = n*4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeroEvents,List.length_append,ih,observations_length,Nat.succ_mul]
    rfl

theorem zero_grant (s : CPU)
    (w : (Access.write (s.reg 30) .double).permitted s.mem = true) :
    DataGrants zeroRound s := by
  refine ⟨?_,rfl,rfl,rfl,trivial⟩
  change ((Access.write (s.reg 30 + 0#64) .double).permitted s.mem && true) = true
  simpa using w

theorem zero_path {base : Addr} (s : CPU) (pc : s.pc = base + 154#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (count : s.reg 7 = 6#64)
    (w : ∀ i < 6, (Access.write (s.reg 30 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (n : Nat) (bound : n ≤ 6) : Replay base s (zeroEvents s n) (zeroPrefix s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := path.keeps_code image entry
    have h := clear_effect s count n (by omega)
    have here : (zeroPrefix s n).pc = base + 154#64 := by
      rw [h.pc,if_neg (by omega : n ≠ 6),pc]
    have data := zero_grant (zeroPrefix s n) (by rw [h.target];exact path.granted _ (w n bound))
    rw [zeroEvents,zeroPrefix]
    exact path.append (fragment_replay clear_checked here ready code data)

#print axioms Replay.granted
#print axioms block_linked
#print axioms zero_length
#print axioms zero_grant
#print axioms zero_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64
