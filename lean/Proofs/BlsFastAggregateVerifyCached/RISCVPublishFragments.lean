import Proofs.BlsFastAggregateVerifyCached.RISCVPublishEffect
import Proofs.BlsFastAggregateVerifyCached.RISCVInitPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish

open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (Op observations DataGrants runDecoded observations_length)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsCoreVerifyPoint.RISCV64 (cycleEvents cycle_effect prefix_facts Grants
  word_copy_grants copyCycle Chunk scalar block_public cycle_length)
open Crypto.BlsKeyCacheFill (Word Buffers)
open Crypto.BlsKeyCacheFill.RISCV64 (keyStart)
open Crypto.X25519.Invert.RISCV64 (execute)

def prepareKey := [scalar (.add 27 0 10) 2,scalar (.add 29 0 25) 2,
    scalar (.addi 30 26 8) 4,scalar (.addi 7 0 6) 2]
def preparePoint := [scalar (.addi 29 2 144) 4,scalar (.addi 30 26 56) 4,scalar (.addi 7 0 12) 2]
def testResult := [scalar (.branch .ne 27 0 40) 4]
def finish (ok : Bool) := [scalar (.addi 5 0 (if ok then 1 else 2)) 2,
    scalar (.store .double 5 26 0) 4,scalar (.jump (if ok then 10 else 80)) 2]

theorem fragments :
    checkFragment 274 prepareKey = true ∧ checkFragment 284 copyCycle = true ∧
    checkFragment 302 testResult = true ∧ checkFragment 306 preparePoint = true ∧
    checkFragment 316 copyCycle = true ∧ checkFragment 334 (finish true) = true ∧
    checkFragment 342 (finish false) = true := by decide +kernel

theorem prepare_key (s : CPU) : runDecoded prepareKey s = execute keyStart s := by
  rw [Crypto.BlsKeyCacheFill.RISCV64.copy_bytes.1]
  rfl

theorem prepare_point (s : CPU) : runDecoded preparePoint s = execute pointStart s := rfl

theorem test_result (s : CPU) : runDecoded testResult s = execute branch s := rfl

theorem finish_valid (s : CPU) : runDecoded (finish true) s = execute validEntry s := rfl

theorem finish_invalid (s : CPU) : runDecoded (finish false) s = execute invalidEntry s := rfl

def tagWrite (s : CPU) := (Access.write (s.reg 26#5) .double).permitted s.mem = true

theorem tag_grant (ok : Bool) (s : CPU) (write : tagWrite s) : DataGrants (finish ok) s := by
  refine ⟨rfl,?_,rfl,trivial⟩
  let next := (scalar (.addi 5 0 (if ok then 1 else 2)) 2).step s
  have target : next.reg 26#5 = s.reg 26#5 := by
    change ((Crypto.RISCV64.Instruction.mk (.addi 5 0 (if ok then 1 else 2)) 2).step s).reg 26#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance]
  change (Access.write (next.reg 26#5 + 0#64) .double).permitted next.mem && true = true
  rw [BitVec.add_zero,target]
  simpa using (show (Access.write (s.reg 26#5) .double).permitted next.mem = true from write)

theorem copy_linked (c : Chunk) {base : Addr} {off : Nat} (check : checkFragment off copyCycle = true) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (count : s.reg 7#5 = BitVec.ofNat 64 c.words) (rights : Grants s c.words)
    (n : Nat) (bound : n ≤ c.words) : Replay base s (cycleEvents s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := path.keeps_code image entry
    have h := prefix_facts c s count n (show n ≤ c.words by omega)
    have here : (copyPrefix s n).pc = base + BitVec.ofNat 64 off := by
      rw [h.pc,if_pos (show n < c.words from bound),BitVec.add_zero,pc]
    obtain ⟨rd,wr⟩ := rights n bound
    have data := word_copy_grants (copyPrefix s n) (by rw [h.source];exact path.granted _ rd)
      (by rw [h.dest];exact path.granted _ wr)
    rw [cycleEvents,cycle_effect]
    exact path.append (fragment_replay check here ready code data)

#print axioms fragments
#print axioms prepare_key
#print axioms prepare_point
#print axioms test_result
#print axioms finish_valid
#print axioms finish_invalid
#print axioms tag_grant
#print axioms copy_linked

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Publish
