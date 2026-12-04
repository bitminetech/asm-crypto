import Proofs.AES128GHASH.ARM64.FullLoop
import Proofs.AES128GHASH.ARM64.NativeInner

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64

def fullCycleCode := (emptyGate ++ fullGate) ++ ((prepareFull ++ innerCode 128) ++ saveProduct)

theorem full_cycle_replay {base : BitVec 64} (s : Arm64.State)
    (atHead : s.pc = base + 0x20#64) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) (full : 16 ≤ (count s).toNat)
    (constant : hasReduction s) (read : readPair s (s.readReg64 .x2)) :
    ∃ trace, Replay (image base) s fullCycleCode trace (runFullCycle s) := by
  let tested := runDecoded emptyGate s
  let routed := afterGuards s
  let ready := runDecoded prepareFull routed
  let block := runMultiply ready 128
  have nonzero : s.readReg64 .x3 ≠ 0#64 := by
    intro z
    change 16 ≤ (s.readReg64 .x3).toNat at full
    simp [z] at full
  have branch : tested = s.setPC (s.pc + 4#64) := by
    unfold tested
    rw [empty_gate_effect, if_neg nonzero]
  have testedLive : tested.status = .Running := by rw [branch]; exact live
  have testedPC : tested.pc = base + 0x24#64 := by
    rw [branch, show (s.setPC (s.pc + 4#64)).pc = s.pc + 4#64 from rfl, atHead, BitVec.add_assoc]
    rfl
  obtain ⟨e0, r0⟩ := fragment_replay outer_code_bound.2.1 atHead loaded testedLive
  obtain ⟨gatePC, gateMem, _, gateLive, gateRegs⟩ := full_guards_effect s full
  have routedLive : routed.status = .Running := gateLive.trans live
  have routedPC : routed.pc = base + 0x50#64 := by rw [gatePC, atHead, BitVec.add_assoc]; rfl
  obtain ⟨e1, r1⟩ := fragment_replay outer_code_bound.2.2.1 testedPC
    (r0.keeps_code (checkStraightLine_permitted outer_code_bound.2.1) loaded) routedLive
  have gates := r0.append r1
  have routeCode := r1.keeps_code (checkStraightLine_permitted outer_code_bound.2.2.1)
    (r0.keeps_code (checkStraightLine_permitted outer_code_bound.2.1) loaded)
  have routeRead : readPair routed (routed.readReg64 .x2) := by unfold readPair; rw [gateMem, gateRegs]; exact read
  obtain ⟨_, _, _, _, _, _, readyCount, readyReduction, _, _, readyStatus, readyMove, _⟩ :=
    prepare_effect routed routeRead
  have readyConst : hasReduction ready := readyReduction.trans ((gateRegs (.gpr 15#5)).trans constant)
  have readyPC : ready.pc = base + 0x7c#64 := by rw [readyMove, routedPC, BitVec.add_assoc]; rfl
  have readyLive : ready.status = .Running := readyStatus.trans routedLive
  obtain ⟨before, pre⟩ := fragment_replay outer_code_bound.2.2.2.1 routedPC routeCode readyLive
  have readyCode := pre.keeps_code (checkStraightLine_permitted outer_code_bound.2.2.2.1) routeCode
  obtain ⟨middle, mult, _⟩ := inner_replay ready 128 readyConst readyCount (by decide) readyPC readyLive readyCode
  have productPC : block.pc = base + 0xb4#64 := by
    have move := (multiply_effect ready readyConst 128 128 (by decide) (by decide) readyCount).2.2.2.2.2.1
    rw [show block.pc = _ from move, readyPC, if_pos (by decide), BitVec.add_assoc]
    rfl
  have savedLive : (runDecoded saveProduct block).status = .Running :=
    (save_effect block).2.2.2.2.2.1.trans mult.done_running
  obtain ⟨endTrace, finish⟩ := fragment_replay outer_code_bound.2.2.2.2.1 productPC
    (mult.keeps_code (inner_code_local 128) readyCode) savedLive
  exact ⟨_, gates.append ((pre.append mult).append finish)⟩

def fullLoopCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => fullLoopCode n ++ fullCycleCode

theorem full_cycle_local : fullCycleCode.all localInstruction = true := by
  simp [fullCycleCode, checkStraightLine_permitted outer_code_bound.2.1,
    checkStraightLine_permitted outer_code_bound.2.2.1, checkStraightLine_permitted outer_code_bound.2.2.2.1,
    inner_code_local 128, checkStraightLine_permitted outer_code_bound.2.2.2.2.1]

theorem full_loop_local (n : Nat) : (fullLoopCode n).all localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullLoopCode, ih, full_cycle_local]

theorem full_blocks_replay {base : BitVec 64} (s : Arm64.State) (n : Nat)
    (atHead : s.pc = base + 0x20#64) (live : s.status = .Running)
    (loaded : (image base).CodeLoaded s.mem) (enough : 16 * n ≤ (count s).toNat)
    (constant : hasReduction s)
    (read : ∀ i < n, readPair s (s.readReg64 .x2 + BitVec.ofNat 64 (16 * i))) :
    ∃ trace, Replay (image base) s (fullLoopCode n) trace (runFullBlocks s n) := by
  induction n with
  | zero => exact ⟨[], .nil s live⟩
  | succ n ih =>
    let current := runFullBlocks s n
    have prevFits : 16 * n ≤ (count s).toNat := by omega
    have prevRead (i : Nat) (fit : i < n) := read i (by omega)
    obtain ⟨left, first⟩ := ih prevFits prevRead
    have progress := full_blocks_progress s n prevFits constant prevRead
    have ptr : readPair current (current.readReg64 .x2) := by
      unfold readPair
      rw [progress.mem, progress.cursor]
      exact read n (by omega)
    have more : 16 ≤ (count current).toNat := by rw [progress.left]; omega
    obtain ⟨right, next⟩ := full_cycle_replay current (progress.pc.trans atHead)
      first.done_running (first.keeps_code (full_loop_local n) loaded) more progress.constant ptr
    exact ⟨_, first.append next⟩

#print axioms full_blocks_replay
end AES128GHASH.ARM64
