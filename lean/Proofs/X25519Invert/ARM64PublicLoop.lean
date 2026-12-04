import Proofs.X25519Invert.ARM64PublicControl
import Proofs.X25519Invert.ARM64LoopFrame

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private structure RoundEntry (base : BitVec 64) (i : Fin 255) (s : Arm64.State) : Prop where
  pc : s.pc = base + 0x44#64
  index : s.readReg64 .x20 = BitVec.ofNat 64 i.val
  code : (image base).CodeLoaded s.mem
  multiply : (Routine.multiply.image base).CodeLoaded s.mem
  live : s.status = .Running
  resources : RoundResources s i

private structure TableEntry (base : BitVec 64) (i : Fin 255) (s : Arm64.State) : Prop where
  path : LinkedReplay base s (CallSite.square.events s) (productCall .square s)
  pc : (productCall .square s).pc = base + 0x54#64
  stack : (productCall .square s).sp = s.sp
  index : (productCall .square s).readReg64 .x20 = BitVec.ofNat 64 i.val

private theorem RoundEntry.table {base i s} (r : RoundEntry base i s) : TableEntry base i s := by
  have path := (CallSite.square.events_path r.pc r.code r.multiply r.live r.resources.square).1
  obtain ⟨_, _, _, pc, sp, _, index⟩ := CallSite.square.runMultiply r.pc r.code r.multiply r.live r.resources.square
  have outPC : (productCall .square s).pc = base + 0x54#64 := by
    rw [show (productCall .square s).pc = _ from pc, BitVec.add_assoc]
    rfl
  exact ⟨path, outPC, sp, index.trans r.index⟩

private structure ProductsExit (base : BitVec 64) (i : Fin 255) (s : Arm64.State) : Prop where
  path : LinkedReplay base s (productEvents s i) (afterProducts s i)
  pc : (afterProducts s i).pc = base + 0x78#64
  stack : (afterProducts s i).sp = s.sp
  index : (afterProducts s i).readReg64 .x20 = BitVec.ofNat 64 i.val

private theorem RoundEntry.products {base i s} (r : RoundEntry base i s) : ProductsExit base i s := by
  have square := r.table
  obtain ⟨table, jump⟩ := table_trace _ i.isLt square.pc square.index (square.path.keeps_code r.code)
    square.path.final_running r.resources.tableRead r.resources.tableWord
  have path := square.path.append table
  have index := table_counter _ i.isLt square.index r.resources.tableRead r.resources.tableWord
  have tableSP : (afterSquare s).sp = s.sp :=
    (table_stack _ i.isLt square.index r.resources.tableRead r.resources.tableWord).1.trans square.stack
  cases bit : exponent.testBit i.val with
  | false =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [afterProducts, productEvents, bit, Bool.false_eq_true, if_false, List.append_nil] using path
    · simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using jump
    · simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using tableSP
    · simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using index
  | true =>
    have selected : (afterSquare s).pc = base + 0x68#64 := by simpa only [bit, if_true] using jump
    have next := (CallSite.multiply.events_path selected (path.keeps_code r.code) (path.keeps_code r.multiply)
      path.final_running (r.resources.multiply bit)).1
    obtain ⟨_, _, _, pc, sp, _, count⟩ := CallSite.multiply.runMultiply selected (path.keeps_code r.code)
      (path.keeps_code r.multiply) path.final_running (r.resources.multiply bit)
    have finish : (productCall .multiply (afterSquare s)).pc = base + 0x78#64 := by
      rw [show (productCall .multiply (afterSquare s)).pc = _ from pc, BitVec.add_assoc]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [productEvents, afterProducts, bit, if_true] using path.append next
    · simpa only [afterProducts, bit, if_true] using finish
    · simpa only [afterProducts, bit, if_true] using sp.trans tableSP
    · simpa only [afterProducts, bit, if_true] using count.trans index

private theorem round_public {base i s t} (a : RoundEntry base i s) (b : RoundEntry base i t)
    (sp : s.sp = t.sp) : roundEvents s i = roundEvents t i := by
  have squareA := a.table
  have squareB := b.table
  have sameSquare := CallSite.square.events_public a.pc (a.pc.trans b.pc.symm) sp a.code b.code
    a.multiply b.multiply a.live b.live a.resources.square b.resources.square
  have sameTable := table_is_public i (squareA.pc.trans squareB.pc.symm)
    (squareA.stack.trans (sp.trans squareB.stack.symm)) squareA.index squareB.index
    a.resources.tableRead b.resources.tableRead a.resources.tableWord b.resources.tableWord
    squareA.path.final_running squareB.path.final_running
  have beforeLatchA := a.products
  have beforeLatchB := b.products
  have latch := latch_is_public i beforeLatchA.pc beforeLatchB.pc
    (beforeLatchA.stack.trans (sp.trans beforeLatchB.stack.symm)) beforeLatchA.index beforeLatchB.index
    (beforeLatchA.path.keeps_code a.code) (beforeLatchB.path.keeps_code b.code)
    beforeLatchA.path.final_running beforeLatchB.path.final_running
  unfold roundEvents productEvents
  rw [sameSquare, sameTable, latch]
  split
  · rename_i bit
    obtain ⟨testA, pcA⟩ := table_trace _ i.isLt squareA.pc squareA.index (squareA.path.keeps_code a.code)
      squareA.path.final_running a.resources.tableRead a.resources.tableWord
    obtain ⟨testB, pcB⟩ := table_trace _ i.isLt squareB.pc squareB.index (squareB.path.keeps_code b.code)
      squareB.path.final_running b.resources.tableRead b.resources.tableWord
    have startA : (afterSquare s).pc = base + 0x68#64 := by simpa only [bit, if_true] using pcA
    have startB : (afterSquare t).pc = base + 0x68#64 := by simpa only [bit, if_true] using pcB
    have pathA := squareA.path.append testA
    have pathB := squareB.path.append testB
    have stackA : (afterSquare s).sp = s.sp :=
      (table_stack _ i.isLt squareA.index a.resources.tableRead a.resources.tableWord).1.trans squareA.stack
    have stackB : (afterSquare t).sp = t.sp :=
      (table_stack _ i.isLt squareB.index b.resources.tableRead b.resources.tableWord).1.trans squareB.stack
    rw [CallSite.multiply.events_public startA (startA.trans startB.symm) (stackA.trans (sp.trans stackB.symm))
      (pathA.keeps_code a.code) (pathB.keeps_code b.code) (pathA.keeps_code a.multiply) (pathB.keeps_code b.multiply)
      pathA.final_running pathB.final_running (a.resources.multiply bit) (b.resources.multiply bit)]
  · rfl

theorem loop_public {base : BitVec 64} {s t : Arm64.State} (n : Nat) (fits : n < 255)
    (pcS : s.pc = base + 0x44#64) (pcT : t.pc = base + 0x44#64) (sp : s.sp = t.sp)
    (idxS : s.readReg64 .x20 = BitVec.ofNat 64 n) (idxT : t.readReg64 .x20 = BitVec.ofNat 64 n)
    (codeS : (image base).CodeLoaded s.mem) (codeT : (image base).CodeLoaded t.mem)
    (mulS : (Routine.multiply.image base).CodeLoaded s.mem) (mulT : (Routine.multiply.image base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (resS : LoopResources n fits s) (resT : LoopResources n fits t) : loopEvents n fits s = loopEvents n fits t := by
  induction n generalizing s t with
  | zero => exact round_public ⟨pcS, idxS, codeS, mulS, liveS, resS⟩ ⟨pcT, idxT, codeT, mulT, liveT, resT⟩ sp
  | succ n ih =>
    obtain ⟨currentS, moreS⟩ := resS
    obtain ⟨currentT, moreT⟩ := resT
    let i : Fin 255 := ⟨n + 1, fits⟩
    have same := round_public (i := i) ⟨pcS, idxS, codeS, mulS, liveS, currentS⟩
      ⟨pcT, idxT, codeT, mulT, liveT, currentT⟩ sp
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
      (nextIndex _ counterS) (nextIndex _ counterT) (pathS.keeps_code codeS) (pathT.keeps_code codeT)
      (pathS.keeps_code mulS) (pathT.keeps_code mulT) pathS.final_running pathT.final_running moreS moreT
    exact congrArg₂ List.append same rest

end Crypto.X25519.Invert.ARM64
