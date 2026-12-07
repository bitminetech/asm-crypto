import Proofs.BlsFp2Sqrt.ARMBranch
import Proofs.BlsFp2Sqrt.ARMCheckTrace

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (run_append decodeAt checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

def compareBeforeBranch : List Instr := checkPrefix ++ [decrement]

theorem compare_sites {off : Nat} (which : off = 140 ∨ off = 320) :
    checkStraightLine wrapperImage off compareBeforeBranch = true ∧
      decodeAt wrapperImage (off + 20) = some (repeatLoop (-20#64)) := by
  rcases which with rfl | rfl <;> decide +kernel

theorem check_pair_linked {base : Address} {s : State} {off : Nat}
    (which : off = 140 ∨ off = 320) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (left : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (right : s.mem.canRead (s.readReg64 .x14) 8 = true) :
    LinkedExecution (imageAt base) s (decodedEvents checkPair s) (runDecoded checkPair s) := by
  obtain ⟨bodyCode, branchCode⟩ := compare_sites which
  let mid := runDecoded compareBeforeBranch s
  have beforeBranch : mid = execute decrement (compared s) := by
    unfold mid compareBeforeBranch
    rw [run_append, prefix_state s left right]
    rfl
  have midLive : mid.status = .Running := by
    rw [beforeBranch, decrement_state]
    exact live
  have midPC : mid.pc = base + BitVec.ofNat 64 (off + 20) := by
    rw [beforeBranch, decrement_state]
    change s.pc + 16#64 + 4#64 = _
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  obtain ⟨trace, replay⟩ := fragment_replay bodyCode pc loaded midLive
  have fragment : LinkedExecution (imageAt base) s trace mid :=
    replay_linked (routine := Image.wrapper) replay (checkStraightLine_permitted bodyCode)
  have fits : off + 20 < 2^64 := by rcases which with h|h <;> omega
  have jump := branch_at true Reg.x16 (-20#64) midPC fits midLive (fragment.keeps_code loaded) branchCode
  change LinkedExecution (imageAt base) mid [instructionObservation (repeatLoop (-20#64)) mid]
    (execute (repeatLoop (-20#64)) mid) at jump
  have code : checkPair = compareBeforeBranch ++ [repeatLoop (-20#64)] := by decide +kernel
  rw [code, run_append, decodedEvents_append]
  rw [← replay.decoded_events]
  exact fragment.append jump

theorem check_loop_linked {base : Address} {off : Nat}
    (n : Nat) (s : State) (which : off = 140 ∨ off = 320)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (small : n < 2^64) (counter : s.readReg64 .x16 = BitVec.ofNat 64 n)
    (left : readableWords s.mem n (s.readReg64 .x13))
    (right : readableWords s.mem n (s.readReg64 .x14)) :
    LinkedExecution (imageAt base) s (decodedEvents (compareLoop n) s) (runDecoded (compareLoop n) s) := by
  induction n generalizing s with
  | zero => exact .nil s live
  | succ n ih =>
    obtain ⟨left, leftRest⟩ := left
    obtain ⟨right, rightRest⟩ := right
    let t := runDecoded checkPair s
    have path := check_pair_linked which pc loaded live left right
    have effect := pair_state s left right
    have nextLive : t.status = .Running := by rw [show t = _ from effect]; exact live
    by_cases last : n = 0
    · subst n
      simpa only [compareLoop, List.append_nil] using path
    · have nextPC : t.pc = s.pc := by
        rw [show t = _ from effect]
        change (if s.readReg64 .x16 = 1#64 then _ else _) = _
        apply if_neg
        intro h
        rw [counter] at h
        have numeric := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at numeric
        omega
      have nextCount : t.readReg64 .x16 = BitVec.ofNat 64 n := by
        rw [show t = _ from effect]
        change s.readReg64 .x16 - 1#64 = _
        rw [counter, BitVec.ofNat_add]
        bv_omega
      have mem : t.mem = s.mem := by rw [show t = _ from effect]; rfl
      have first : t.readReg64 .x13 = s.readReg64 .x13 + 8#64 := by rw [show t = _ from effect]; rfl
      have second : t.readReg64 .x14 = s.readReg64 .x14 + 8#64 := by rw [show t = _ from effect]; rfl
      have rest := ih t (nextPC.trans pc) (path.keeps_code loaded) nextLive (by omega) nextCount
        (by rwa [mem, first]) (by rwa [mem, second])
      change LinkedExecution (imageAt base) s (decodedEvents (checkPair ++ compareLoop n) s)
        (runDecoded (checkPair ++ compareLoop n) s)
      rw [run_append, decodedEvents_append]
      exact path.append rest

end Crypto.BlsFp2Sqrt.ARM64
