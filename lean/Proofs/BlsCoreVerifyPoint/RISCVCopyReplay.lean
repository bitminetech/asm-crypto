import Proofs.BlsCoreVerifyPoint.RISCVSetupReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64
open Crypto.BlsCoreVerifyPoint.Image

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants public_fragment observations observations_length runDecoded run_append)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Crypto.RISCV64 (Access Instruction reg_put reg_advance)
open Crypto.AES128CTR.RISCV64 (observations public_final_fetch)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)

theorem Replay.granted {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Replay base s events t) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.permitted_after s a allowed)

theorem word_copy_grants (s : CPU)
    (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants copyCycle s := by
  change ((Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem && true = true) ∧ _
  rw [BitVec.add_zero]
  refine ⟨by simpa using read, ?_, rfl, rfl, rfl, rfl, trivial⟩
  let next := (scalar (.load .double 28 29 0) 4).step s
  have dst : next.reg 30#5 = s.reg 30#5 := by
    change ((Instruction.mk (.load .double 28 29 0) 4).step s).reg 30#5 = _
    simp (config := {decide := true}) [Instruction.step, reg_put, reg_advance]
  change (Access.write (next.reg 30#5 + 0#64) .double).permitted next.mem && true = true
  rw [BitVec.add_zero, dst]
  simpa using write


def cycleEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => cycleEvents s n ++ observations copyCycle (copyPrefix s n)

theorem cycle_length (s : CPU) (n : Nat) : (cycleEvents s n).length = n*6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycleEvents,List.length_append,ih,observations_length,Nat.succ_mul]
    rfl

def Grants (s : CPU) (n : Nat) := ∀ i < n,
  (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true ∧
  (Access.write (s.reg 30#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem block_linked {base : Addr} (c : Chunk) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.body)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s)
    (count : s.reg 7#5 = BitVec.ofNat 64 c.words) (rights : Grants s c.words)
    (n : Nat) (bound : n ≤ c.words) : Replay base s (cycleEvents s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := path.keeps_code image entry
    have h := prefix_facts c s count n (by omega)
    have here : (copyPrefix s n).pc = base + BitVec.ofNat 64 c.body := by
      rw [h.pc,if_pos (by omega),BitVec.add_zero,pc]
    obtain ⟨rd,wr⟩ := rights n bound
    have data := word_copy_grants (copyPrefix s n) (by rw [h.source];exact path.granted _ rd)
      (by rw [h.dest];exact path.granted _ wr)
    rw [cycleEvents,cycle_effect]
    exact path.append (fragment_replay (body_checked c) here ready code data)

theorem block_public (c : Chunk) (s t : CPU)
    (left : s.reg 7#5 = BitVec.ofNat 64 c.words) (right : t.reg 7#5 = BitVec.ofNat 64 c.words)
    (pc : s.pc = t.pc) (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5)
    (n : Nat) (bound : n ≤ c.words) : cycleEvents s n = cycleEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycleEvents,cycleEvents,ih (by omega)]
    have a := prefix_facts c s left n (by omega)
    have b := prefix_facts c t right n (by omega)
    have same : PublicFlow [29#5,30#5] (copyPrefix s n) (copyPrefix t n) := by
      refine ⟨by rw [a.pc,b.pc,pc],?_⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.source,b.source,src]
      · rw [a.dest,b.dest,dst]
    exact congrArg (List.append (cycleEvents t n)) (public_final_fetch
      (ops := copyCycle.take 5) (last := scalar (.branch .ne 7 0 (-14#64)) 4)
      (by decide +kernel) same (by intro; rfl))

#print axioms Replay.granted
#print axioms word_copy_grants
#print axioms cycle_length
#print axioms block_linked
#print axioms block_public

end Crypto.BlsCoreVerifyPoint.RISCV64
