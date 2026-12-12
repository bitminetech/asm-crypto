import Proofs.KzgFrPow.ARMScan
import Proofs.KzgFrPow.ARMPublicLatch

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

structure ScanReady (base : Word) (e : ExponentWords) (s : State) (index : Nat) : Prop where
  pc : s.pc = base + 0x60#64
  loaded : (imageAt base .power).CodeLoaded s.mem
  inputs : ExponentMemory s e
  live : s.status = .Running
  counter : s.readReg64 .x21 = BitVec.ofNat 64 index

private theorem test_paired {base : Word} {e : ExponentWords} {s t : State} (i : Fin 256)
    (a : ScanReady base e s i.val) (b : ScanReady base e t i.val)
    (sameStack : s.sp = t.sp) (sameTable : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ trace, trace.length = 4 ∧
      LinkedExecution (imageAt base) s trace (examined e s i.val) ∧
      LinkedExecution (imageAt base) t trace (examined e t i.val) :=
  BitSite.scan.paired_test i a.pc b.pc a.loaded b.loaded sameStack sameTable a.counter b.counter
    a.inputs b.inputs a.live b.live

private structure ScanProgress (base : Word) (e : ExponentWords) (s t : State) (index : Nat) : Prop where
  code : (imageAt base .power).CodeLoaded t.mem
  frame : ControlFrame s t
  position : t.pc = base + (if index = 0 then 0x78#64 else 0x60#64)
  counter : 0 < index → t.readReg64 .x21 = BitVec.ofNat 64 (index - 1)

private theorem ScanProgress.ready {base : Word} {e : ExponentWords} {s t : State} {i : Nat}
    (first : ScanReady base e s i) (next : ScanProgress base e s t i) (more : 0 < i) :
    ScanReady base e t (i - 1) := by
  have pc : t.pc = base + 0x60#64 := by
    simpa only [if_neg (Nat.ne_of_gt more)] using next.position
  exact ⟨pc, next.code, first.inputs.keep next.frame.exponent next.frame.memory, next.frame.status.trans first.live,
    next.counter more⟩

private theorem scan_prefix_pair {base : Word} {e : ExponentWords} {s t : State} (i : Fin 256)
    (a : ScanReady base e s i.val) (b : ScanReady base e t i.val)
    (sameStack : s.sp = t.sp) (sameTable : s.readReg64 .x20 = t.readReg64 .x20)
    (zeroBit : e.value.testBit i.val = false) :
    (∃ trace, trace.length = 6 ∧
      LinkedExecution (imageAt base) s trace (retested e s i.val) ∧
      LinkedExecution (imageAt base) t trace (retested e t i.val)) ∧
    ScanProgress base e s (retested e s i.val) i.val ∧
    ScanProgress base e t (retested e t i.val) i.val := by
  let u := examined e s i.val
  let v := examined e t i.val
  obtain ⟨trace, length, first, second⟩ := test_paired i a b sameStack sameTable
  obtain ⟨_, pcS, stageS, indexS⟩ := scan_test i a.pc a.loaded a.inputs a.live a.counter
  obtain ⟨_, pcT, stageT, indexT⟩ := scan_test i b.pc b.loaded b.inputs b.live b.counter
  have latchS : u.pc = base + 0x70#64 := by simpa only [zeroBit, Bool.false_eq_true, if_false] using pcS
  have latchT : v.pc = base + 0x70#64 := by simpa only [zeroBit, Bool.false_eq_true, if_false] using pcT
  have loadS := first.keeps_code a.loaded
  have loadT := second.keeps_code b.loaded
  have liveS := stageS.status.trans a.live
  have liveT := stageT.status.trans b.live
  obtain ⟨rest, units, followedS, followedT⟩ := LatchSite.scan.paired i latchS latchT
    (stageS.stack.trans (sameStack.trans stageT.stack.symm)) indexS indexT loadS loadT liveS liveT
  obtain ⟨_, nextS, preservedS, countS⟩ := scan_decrement i latchS loadS liveS indexS
  obtain ⟨_, nextT, preservedT, countT⟩ := scan_decrement i latchT loadT liveT indexT
  refine ⟨⟨trace ++ rest, ?_, first.append followedS, second.append followedT⟩, ?_, ?_⟩
  · rw [List.length_append, length, units]
  · exact ⟨followedS.keeps_code loadS, ControlFrame.trans stageS preservedS, nextS, countS⟩
  · exact ⟨followedT.keeps_code loadT, ControlFrame.trans stageT preservedT, nextT, countT⟩

private theorem skip_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    instructionObservation skipRounds s = instructionObservation skipRounds t := by
  change (⟨s.pc, s.pc + 80#64, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + 80#64, t.sp, t.sp, []⟩
  rw [pc, stack]

def scanCount (e : ExponentWords) : Nat → Nat
  | 0 => 0
  | i + 1 => if e.value.testBit i then 4 else if i = 0 then 7 else 6 + scanCount e i

theorem scan_count_bound (e : ExponentWords) (i : Nat) : scanCount e i ≤ 6 * i + 1 := by
  induction i with
  | zero => simp [scanCount]
  | succ n ih =>
    rw [scanCount]
    split <;> first | omega | (split <;> omega)

set_option maxRecDepth 8192 in
theorem scan_paired {base : Word} {e : ExponentWords} {s t : State} (i : Nat) (bounded : i < 256)
    (a : ScanReady base e s i) (b : ScanReady base e t i)
    (sameStack : s.sp = t.sp) (sameTable : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ trace, trace.length = scanCount e (i + 1) ∧
      LinkedExecution (imageAt base) s trace (scanFor e (i + 1) s) ∧
      LinkedExecution (imageAt base) t trace (scanFor e (i + 1) t) := by
  induction i generalizing s t with
  | zero =>
    let u := retested e s 0
    let v := retested e t 0
    cases bit : e.value.testBit 0
    · obtain ⟨⟨trace, length, left, right⟩, advanceS, advanceT⟩ :=
        scan_prefix_pair ⟨0, by decide⟩ a b sameStack sameTable bit
      have pcS : u.pc = base + 0x78#64 := advanceS.position
      have pcT : v.pc = base + 0x78#64 := advanceT.position
      obtain ⟨skipS, _, _⟩ := skipped_to_output pcS advanceS.code (advanceS.frame.status.trans a.live)
      obtain ⟨skipT, _, _⟩ := skipped_to_output pcT advanceT.code (advanceT.frame.status.trans b.live)
      have skipEq := skip_public (pcS.trans pcT.symm) (advanceS.frame.stack.trans (sameStack.trans advanceT.frame.stack.symm))
      have stop (state : State) : scanFor e (0 + 1) state = zeroExit e state := by
        rw [scanFor, if_neg (by simp [bit]), if_pos rfl]
      rw [stop, stop]
      rw [← skipEq] at skipT
      exact ⟨trace ++ [instructionObservation skipRounds u], by simp [length, scanCount, bit], left.append skipS, right.append skipT⟩
    · obtain ⟨trace, length, left, right⟩ := test_paired ⟨0, by decide⟩ a b sameStack sameTable
      have hit (state : State) : scanFor e (0 + 1) state = examined e state 0 := by rw [scanFor, if_pos bit]
      rw [hit, hit]
      exact ⟨trace, by simp [length, scanCount, bit], left, right⟩
  | succ i ih =>
    let idx : Fin 256 := ⟨i + 1, bounded⟩
    cases bit : e.value.testBit (i + 1)
    · let u := retested e s (i + 1)
      let v := retested e t (i + 1)
      obtain ⟨⟨trace, length, left, right⟩, readyA, bt⟩ := scan_prefix_pair idx a b sameStack sameTable bit
      have pos : 0 < idx.val := by dsimp [idx]; omega
      have readyS : ScanReady base e u i := readyA.ready a pos
      have readyT : ScanReady base e v i := bt.ready b pos
      obtain ⟨tail, bound, laterS, laterT⟩ := ih (by omega) readyS readyT
        (readyA.frame.stack.trans (sameStack.trans bt.frame.stack.symm))
        (readyA.frame.exponent.trans (sameTable.trans bt.frame.exponent.symm))
      have keep (state : State) : scanFor e (i + 1 + 1) state = scanFor e (i + 1) (retested e state (i + 1)) := by
        rw [scanFor, if_neg (by simp [bit]), if_neg (by omega : i + 1 ≠ 0)]
      rw [keep, keep]
      exact ⟨trace ++ tail, by simp only [List.length_append, length, bound, scanCount, bit, Bool.false_eq_true, if_false, Nat.succ_ne_zero], left.append laterS, right.append laterT⟩
    · obtain ⟨trace, length, left, right⟩ := test_paired idx a b sameStack sameTable
      have hit (state : State) : scanFor e (i + 1 + 1) state = examined e state (i + 1) := by
        rw [scanFor, if_pos bit]
      rw [hit, hit]
      exact ⟨trace, by simp [length, scanCount, bit], left, right⟩

end Crypto.Kzg.FrPow.ARM64
