import Proofs.X25519Invert.ARM64PublicControl
import Proofs.X25519Invert.ARM64LoopFrame

namespace Crypto.X25519.Invert.ARM64
set_option maxHeartbeats 220000
set_option maxRecDepth 32768

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public decoded_register_frame)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private structure RoundEntry (base : BitVec 64) (i : Fin 255) (s : Arm64.State) : Prop where
  pc : s.pc = base + 0x38#64
  index : s.readReg64 .x20 = BitVec.ofNat 64 i.val
  code : (image base).CodeLoaded s.mem
  multiply : (Routine.multiply.image base).CodeLoaded s.mem
  live : s.status = .Running
  resources : RoundResources s i

private structure TableEntry (base : BitVec 64) (i : Fin 255) (s : Arm64.State) : Prop where
  path : LinkedReplay base s (CallSite.square.events s) (productCall .square s)
  pc : (productCall .square s).pc = base + 0x48#64
  stack : (productCall .square s).sp = s.sp
  index : (productCall .square s).readReg64 .x20 = BitVec.ofNat 64 i.val

private theorem RoundEntry.table {base i s} (r : RoundEntry base i s) : TableEntry base i s := by
  have path := (CallSite.square.events_path r.pc r.code r.multiply r.live r.resources.square).1
  obtain ⟨_, _, _, pc, sp, _, index⟩ := CallSite.square.runMultiply r.pc r.code r.multiply r.live r.resources.square
  have outPC : (productCall .square s).pc = base + 0x48#64 := by
    rw [show (productCall .square s).pc = _ from pc, BitVec.add_assoc]
    rfl
  exact ⟨path, outPC, sp, index.trans r.index⟩

private theorem table_keeps_input (s : Arm64.State) :
    (afterSquare s).readReg64 .x21 = s.readReg64 .x21 :=
  (table_saved_reg (productCall .square s) 21#5 (by decide) (by decide)).trans
    (CallSite.square.keeps_x21 s)

private theorem round_keeps_input (s : Arm64.State) (i : Fin 255) :
    (runRound s i).readReg64 .x21 = s.readReg64 .x21 := by
  unfold runRound
  rw [latch_keeps_pointer, afterProducts]
  split
  · rw [show execute (.b 20) (productCall .multiply (afterSquare s)) =
        (productCall .multiply (afterSquare s)).setPC
          ((productCall .multiply (afterSquare s)).pc + 20#64) from rfl,
      reg_set_pc, CallSite.multiply.keeps_x21, table_keeps_input]
  · exact ((decoded_register_frame (fun r => r == 21) retainSquare (afterSquare s)
      (by decide +kernel)).regs 21#5 (by decide)).trans (table_keeps_input s)

private theorem afterProducts_stack (s : Arm64.State) (i : Fin 255)
    (r : RoundEntry base i s) : (afterProducts s i).sp = s.sp := by
  have latch : (runRound s i).sp = (afterProducts s i).sp := (latch_stack (afterProducts s i)).1
  exact latch.symm.trans (round_frame s i r.pc r.index r.code r.multiply r.live r.resources).stack

private theorem skip_observations {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.b 20) s = instructionObservation (.b 20) t := by
  change (⟨s.pc, s.pc + 20#64, s.sp, s.sp, []⟩ : InstructionObservation) =
    ⟨t.pc, t.pc + 20#64, t.sp, t.sp, []⟩
  rw [pc, sp]

private theorem round_public {base i s t} (a : RoundEntry base i s) (b : RoundEntry base i t)
    (sp : s.sp = t.sp) (input : s.readReg64 .x21 = t.readReg64 .x21) : roundEvents s i = roundEvents t i := by
  have squareA := a.table
  have squareB := b.table
  have sameSquare := CallSite.square.events_public a.pc (a.pc.trans b.pc.symm) sp a.code b.code
    a.multiply b.multiply input a.live b.live a.resources.square b.resources.square
  have sameTable := table_is_public i (squareA.pc.trans squareB.pc.symm)
    (squareA.stack.trans (sp.trans squareB.stack.symm)) squareA.index squareB.index
    a.resources.tableRead b.resources.tableRead a.resources.tableWord b.resources.tableWord
    squareA.path.final_running squareB.path.final_running
  obtain ⟨aPath, apc, aindex⟩ := product_trace s i a.pc a.index a.code a.multiply a.live a.resources
  obtain ⟨bPath, bpc, bindex⟩ := product_trace t i b.pc b.index b.code b.multiply b.live b.resources
  have latch := latch_is_public i apc bpc
    ((afterProducts_stack s i a).trans (sp.trans (afterProducts_stack t i b).symm)) aindex bindex
    (aPath.keeps_code a.code) (bPath.keeps_code b.code) aPath.final_running bPath.final_running
  obtain ⟨testA, pcA⟩ := table_trace _ i.isLt squareA.pc squareA.index (squareA.path.keeps_code a.code)
    squareA.path.final_running a.resources.tableRead a.resources.tableWord
  obtain ⟨testB, pcB⟩ := table_trace _ i.isLt squareB.pc squareB.index (squareB.path.keeps_code b.code)
    squareB.path.final_running b.resources.tableRead b.resources.tableWord
  have pathA := squareA.path.append testA
  have pathB := squareB.path.append testB
  have stackA : (afterSquare s).sp = s.sp :=
    (table_stack _ i.isLt squareA.index a.resources.tableRead a.resources.tableWord).1.trans squareA.stack
  have stackB : (afterSquare t).sp = t.sp :=
    (table_stack _ i.isLt squareB.index b.resources.tableRead b.resources.tableWord).1.trans squareB.stack
  have stack := stackA.trans (sp.trans stackB.symm)
  unfold roundEvents productEvents
  rw [sameSquare, sameTable, latch]
  cases bit : exponent.testBit i.val
  · have startA : (afterSquare s).pc = base + 0x70#64 := by
      simpa only [bit, Bool.false_eq_true, if_false] using pcA
    have startB : (afterSquare t).pc = base + 0x70#64 := by
      simpa only [bit, Bool.false_eq_true, if_false] using pcB
    have liveA := (retain_effect (afterSquare s) (a.resources.retain bit)).2.2.2.1.trans pathA.final_running
    have liveB := (retain_effect (afterSquare t) (b.resources.retain bit)).2.2.2.1.trans pathB.final_running
    obtain ⟨_, x⟩ := fragment_replay fragments.2.2.2.2.2.2.2.2.2 startA (pathA.keeps_code a.code) liveA
    obtain ⟨_, y⟩ := fragment_replay fragments.2.2.2.2.2.2.2.2.2 startB (pathB.keeps_code b.code) liveB
    have same : PublicRegisters [] (afterSquare s) (afterSquare t) :=
      ⟨startA.trans startB.symm, stack, fun _ h => False.elim (List.not_mem_nil h)⟩
    have events := x.decoded_events.symm.trans
      ((replay_public x y same (by intro impossible; contradiction) (by decide +kernel)).1.trans y.decoded_events)
    simp only [Bool.false_eq_true, if_false, events]
  · have startA : (afterSquare s).pc = base + 0x5c#64 := by simpa only [bit, if_true] using pcA
    have startB : (afterSquare t).pc = base + 0x5c#64 := by simpa only [bit, if_true] using pcB
    have keep := (table_keeps_input s).trans (input.trans (table_keeps_input t).symm)
    have call := CallSite.multiply.events_public startA (startA.trans startB.symm) stack
      (pathA.keeps_code a.code) (pathB.keeps_code b.code) (pathA.keeps_code a.multiply) (pathB.keeps_code b.multiply)
      keep pathA.final_running pathB.final_running (a.resources.multiply bit) (b.resources.multiply bit)
    obtain ⟨_, _, _, pcA, spA, _, _⟩ := CallSite.multiply.runMultiply startA (pathA.keeps_code a.code)
      (pathA.keeps_code a.multiply) pathA.final_running (a.resources.multiply bit)
    obtain ⟨_, _, _, pcB, spB, _, _⟩ := CallSite.multiply.runMultiply startB (pathB.keeps_code b.code)
      (pathB.keeps_code b.multiply) pathB.final_running (b.resources.multiply bit)
    let x := productCall .multiply (afterSquare s)
    let y := productCall .multiply (afterSquare t)
    have pc : x.pc = y.pc := pcA.trans pcB.symm
    have sp : x.sp = y.sp := spA.trans (stack.trans spB.symm)
    have branch := skip_observations (s := x) (t := y) pc sp
    change instructionObservation (.b 20) (productCall .multiply (afterSquare s)) =
      instructionObservation (.b 20) (productCall .multiply (afterSquare t)) at branch
    simp only [if_true, call, branch]

theorem loop_public {base : BitVec 64} {s t : Arm64.State} (n : Nat) (fits : n < 255)
    (pcS : s.pc = base + 0x38#64) (pcT : t.pc = base + 0x38#64) (sp : s.sp = t.sp)
    (input : s.readReg64 .x21 = t.readReg64 .x21)
    (idxS : s.readReg64 .x20 = BitVec.ofNat 64 n) (idxT : t.readReg64 .x20 = BitVec.ofNat 64 n)
    (codeS : (image base).CodeLoaded s.mem) (codeT : (image base).CodeLoaded t.mem)
    (mulS : (Routine.multiply.image base).CodeLoaded s.mem) (mulT : (Routine.multiply.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (resS : LoopResources n fits s) (resT : LoopResources n fits t) : loopEvents n fits s = loopEvents n fits t := by
  induction n generalizing s t with
  | zero => exact round_public ⟨pcS, idxS, codeS, mulS, liveS, resS⟩ ⟨pcT, idxT, codeT, mulT, liveT, resT⟩ sp input
  | succ n ih =>
    obtain ⟨currentS, moreS⟩ := resS
    obtain ⟨currentT, moreT⟩ := resT
    let i : Fin 255 := ⟨n + 1, fits⟩
    have same := round_public (i := i) ⟨pcS, idxS, codeS, mulS, liveS, currentS⟩
      ⟨pcT, idxT, codeT, mulT, liveT, currentT⟩ sp input
    obtain ⟨pathS, nextS, counterS⟩ := round_trace s i pcS idxS codeS mulS liveS currentS
    obtain ⟨pathT, nextT, counterT⟩ := round_trace t i pcT idxT codeT mulT liveT currentT
    have rightSP := (round_frame t i pcT idxT codeT mulT liveT currentT).stack
    have nextSP := (round_frame s i pcS idxS codeS mulS liveS currentS).stack.trans (sp.trans rightSP.symm)
    have nextIndex (u : Arm64.State) (index : (runRound u i).readReg64 .x20 = BitVec.ofNat 64 i.val - 1#64) :
        (runRound u i).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have rest := ih (by omega) (by simpa [i] using nextS) (by simpa [i] using nextT) nextSP
      ((round_keeps_input s i).trans (input.trans (round_keeps_input t i).symm))
      (nextIndex _ counterS) (nextIndex _ counterT) (pathS.keeps_code codeS) (pathT.keeps_code codeT)
      (pathS.keeps_code mulS) (pathT.keeps_code mulT) pathS.final_running pathT.final_running moreS moreT
    exact congrArg₂ List.append same rest

end Crypto.X25519.Invert.ARM64
