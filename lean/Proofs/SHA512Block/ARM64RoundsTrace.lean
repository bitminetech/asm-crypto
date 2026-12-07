import Proofs.SHA512Block.ARM64BlockReplay
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private def loadConstant : Arm64.Instr := .ldr .W64 .X64 false .x13 (.PostIndex .x3 8#64)
private def loadMessage : Arm64.Instr := .ldr .W64 .X64 false .x14 (.PostIndex .x4 8#64)

private theorem groupRound_loads (i : Fin 8) :
    groupRound i.val = loadConstant :: loadMessage :: (groupRound i.val).drop 2 := by
  fin_cases i <;> rfl

private theorem loadK_view (s : Arm64.State) (r : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    let out := Arm64.execInstWithSvc Arm64.noSyscalls loadConstant s
    instructionObservation loadConstant s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, s.readReg64 .x3, 8⟩]⟩ ∧
      out.pc = s.pc + 4#64 ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.readReg64 .x4 = s.readReg64 .x4 := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at r
  simp (config := {decide := true}) [loadConstant, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Memory.readSized, r]

private theorem loadW_view (s : Arm64.State) (r : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    let out := Arm64.execInstWithSvc Arm64.noSyscalls loadMessage s
    instructionObservation loadMessage s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨false, s.readReg64 .x4, 8⟩]⟩ ∧
      out.pc = s.pc + 4#64 ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at r
  simp (config := {decide := true}) [loadMessage, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, r]

set_option maxRecDepth 8192 in
private theorem groupRound_public {image : Arm64.Program} {s t u v : Arm64.State} {x y : List InstructionObservation}
    (i : Fin 8) (a : Replay image s (groupRound i.val) x u) (b : Replay image t (groupRound i.val) y v)
    (rK : s.mem.canRead (s.readReg64 .x3) 8 = true) (qK : t.mem.canRead (t.readReg64 .x3) 8 = true)
    (rW : s.mem.canRead (s.readReg64 .x4) 8 = true) (qW : t.mem.canRead (t.readReg64 .x4) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (k : s.readReg64 .x3 = t.readReg64 .x3)
    (w : s.readReg64 .x4 = t.readReg64 .x4) : x = y := by
  have headS := loadK_view s rK
  have headT := loadK_view t qK
  let midS := Arm64.execInstWithSvc Arm64.noSyscalls loadConstant s
  let midT := Arm64.execInstWithSvc Arm64.noSyscalls loadConstant t
  have readS : midS.mem.canRead (midS.readReg64 .x4) 8 = true := by
    rw [show midS.mem = _ from headS.2.2.2.1, show midS.readReg64 .x4 = _ from headS.2.2.2.2]
    exact rW
  have readT : midT.mem.canRead (midT.readReg64 .x4) 8 = true := by
    rw [show midT.mem = _ from headT.2.2.2.1, show midT.readReg64 .x4 = _ from headT.2.2.2.2]
    exact qW
  have secondS := loadW_view midS readS
  have secondT := loadW_view midT readT
  have head : instructionObservation loadConstant s = instructionObservation loadConstant t := by
    rw [headS.1, headT.1, pc, sp, k]
  have midPC : midS.pc = midT.pc := headS.2.1.trans ((congrArg (· + 4#64) pc).trans headT.2.1.symm)
  have midSP : midS.sp = midT.sp := headS.2.2.1.trans (sp.trans headT.2.2.1.symm)
  have midAddr : midS.readReg64 .x4 = midT.readReg64 .x4 := headS.2.2.2.2.trans (w.trans headT.2.2.2.2.symm)
  have middle : instructionObservation loadMessage midS = instructionObservation loadMessage midT := by
    rw [secondS.1, secondT.1, midPC, midSP, midAddr]
  have afterPC := secondS.2.1.trans ((congrArg (· + 4#64) midPC).trans secondT.2.1.symm)
  have afterSP := secondS.2.2.trans (midSP.trans secondT.2.2.symm)
  have check : ∀ j : Fin 8, checkPublicFragment [] ((groupRound j.val).drop 2) = true := by decide +kernel
  rw [groupRound_loads i] at a b
  cases a with
  | step _ _ _ a' =>
    cases a' with
    | step _ _ _ tailS =>
      cases b with
      | step _ _ _ b' =>
        cases b' with
        | step _ _ _ tailT =>
          have same : PublicRegisters [] _ _ := ⟨afterPC, afterSP, by simp⟩
          have endTrace := (replay_public tailS tailT same (by intro absent; contradiction) (check i)).1
          exact congrArg₂ List.cons head (congrArg₂ List.cons middle endTrace)

def groupWordsCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => groupWordsCode n ++ groupRound n

private theorem groupWordsCode_good (n : Nat) (ok : n ≤ 8) :
    (groupWordsCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have checks : ∀ j : Fin 8, (groupRound j.val).all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    have body : (groupRound n).all Crypto.Poly1305.ARM64.localInstruction = true := checks ⟨n, by omega⟩
    simp [groupWordsCode, body, ih (by omega)]

set_option maxRecDepth 8192 in
theorem groupWords_tracePublic {base : Word} {s t : Arm64.State}
    (a : GroupReadAccess s) (b : GroupReadAccess t)
    (pcS : s.pc = base + 136#64) (pcT : t.pc = base + 136#64)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (k : s.readReg64 .x3 = t.readReg64 .x3) (w : s.readReg64 .x4 = t.readReg64 .x4) :
    ∀ n ≤ 8, ∃ e, Replay (blockProgram base) s (groupWordsCode n) e (eightRoundRun s n) ∧
      Replay (blockProgram base) t (groupWordsCode n) e (eightRoundRun t n) := by
  intro n fit
  induction n with
  | zero => exact ⟨[], .nil _ liveS, .nil _ liveT⟩
  | succ n ih =>
    let i : Fin 8 := ⟨n, by omega⟩
    let u := eightRoundRun s n
    let v := eightRoundRun t n
    have p := (eightRoundRun_effect s a n (by omega)).2
    have q := (eightRoundRun_effect t b n (by omega)).2
    have nextS := (eightRoundRun_effect s a (n + 1) fit).2
    have nextT := (eightRoundRun_effect t b (n + 1) fit).2
    obtain ⟨before, x, y⟩ := ih (by omega)
    have pcU : u.pc = base + BitVec.ofNat 64 (136 + 88 * n) := by
      rw [show u.pc = _ from p.pc, pcS, BitVec.ofNat_add, BitVec.add_assoc]
    have pcV : v.pc = base + BitVec.ofNat 64 (136 + 88 * n) := by
      rw [show v.pc = _ from q.pc, pcT, BitVec.ofNat_add, BitVec.add_assoc]
    have checked : ∀ j : Fin 8, checkStraightLine blockProgram (136 + 88 * j.val) (groupRound j.val) = true := by
      decide +kernel
    obtain ⟨m, stageS⟩ := fragment_replay (checked i) pcU
      (x.keeps_code (groupWordsCode_good n (by omega)) textS) (nextS.status.trans liveS)
    obtain ⟨z, stageT⟩ := fragment_replay (checked i) pcV
      (y.keeps_code (groupWordsCode_good n (by omega)) textT) (nextT.status.trans liveT)
    have kU : u.mem.canRead (u.readReg64 .x3) 8 = true := by rw [show u.mem = _ from p.memory, show u.readReg64 .x3 = _ from p.constants]; exact a.table i
    have kV : v.mem.canRead (v.readReg64 .x3) 8 = true := by rw [show v.mem = _ from q.memory, show v.readReg64 .x3 = _ from q.constants]; exact b.table i
    have wU : u.mem.canRead (u.readReg64 .x4) 8 = true := by rw [show u.mem = _ from p.memory, show u.readReg64 .x4 = _ from p.schedule]; exact a.message i
    have wV : v.mem.canRead (v.readReg64 .x4) 8 = true := by rw [show v.mem = _ from q.memory, show v.readReg64 .x4 = _ from q.schedule]; exact b.message i
    have common := groupRound_public i stageS stageT kU kV wU wV (pcU.trans pcV.symm)
      (p.stack.trans (sp.trans q.stack.symm))
      (p.constants.trans ((congrArg (· + BitVec.ofNat 64 (8 * n)) k).trans q.constants.symm))
      (p.schedule.trans ((congrArg (· + BitVec.ofNat 64 (8 * n)) w).trans q.schedule.symm))
    exact ⟨before ++ m, x.append stageS, y.append (common.symm ▸ stageT)⟩

def allRoundGroupsCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => allRoundGroupsCode n ++ (groupWordsCode 8 ++ groupLatch)

theorem allRoundGroupsCode_good (n : Nat) :
    (allRoundGroupsCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have branch : groupLatch.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [allRoundGroupsCode, ih, branch, groupWordsCode_good 8 (by decide)]

private theorem groupLatch_public {image : Arm64.Program} {s t u v : Arm64.State}
    {x y : List InstructionObservation} (a : Replay image s groupLatch x u)
    (b : Replay image t groupLatch y v) (same : PublicRegisters [15#5] s t) : x = y := by
  have verified : checkPublicFragment [15#5] groupLatch = true := by decide +kernel
  exact (replay_public a b same (by intro impossible; contradiction) verified).1

set_option maxRecDepth 8192 in
theorem runGroups_tracePublic {base : Word} {s t : Arm64.State}
    (a : RoundsReadAccess s) (b : RoundsReadAccess t)
    (cA : s.readReg64 .x15 = 10#64) (cB : t.readReg64 .x15 = 10#64)
    (pcS : s.pc = base + 136#64) (pcT : t.pc = base + 136#64)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (k : s.readReg64 .x3 = t.readReg64 .x3) (w : s.readReg64 .x4 = t.readReg64 .x4) :
    ∀ n ≤ 10, ∃ e, Replay (blockProgram base) s (allRoundGroupsCode n) e (runGroups s n) ∧
      Replay (blockProgram base) t (allRoundGroupsCode n) e (runGroups t n) := by
  intro n fit
  induction n with
  | zero => exact ⟨[], .nil _ liveS, .nil _ liveT⟩
  | succ n ih =>
    let u := runGroups s n
    let v := runGroups t n
    have p := runGroups_effect s a cA n (by omega)
    have q := runGroups_effect t b cB n (by omega)
    have finS := runGroups_effect s a cA (n + 1) fit
    have finT := runGroups_effect t b cB (n + 1) fit
    have useS := groupAccess s u n (by omega) a p
    have useT := groupAccess t v n (by omega) b q
    obtain ⟨before, x, y⟩ := ih (by omega)
    have uPC : u.pc = base + 136#64 := by rw [show u.pc = _ from p.pc, if_pos (by omega), BitVec.add_zero, pcS]
    have vPC : v.pc = base + 136#64 := by rw [show v.pc = _ from q.pc, if_pos (by omega), BitVec.add_zero, pcT]
    have ts := x.keeps_code (allRoundGroupsCode_good n) textS
    have tt := y.keeps_code (allRoundGroupsCode_good n) textT
    have sp' := p.stack.trans (sp.trans q.stack.symm)
    have k' := p.table.trans ((congrArg (· + BitVec.ofNat 64 (64 * n)) k).trans q.table.symm)
    have w' := p.schedule.trans ((congrArg (· + BitVec.ofNat 64 (64 * n)) w).trans q.schedule.symm)
    obtain ⟨mid, x', y'⟩ := groupWords_tracePublic useS useT uPC vPC ts tt
      (p.status.trans liveS) (q.status.trans liveT) sp' k' w' 8 (by decide)
    have nextS := (eightRoundRun_effect u useS 8 (by decide)).2
    have nextT := (eightRoundRun_effect v useT 8 (by decide)).2
    have siteS : (eightRoundRun u 8).pc = base + BitVec.ofNat 64 840 := by
      rw [nextS.pc, uPC, BitVec.add_assoc]
      rfl
    have siteT : (eightRoundRun v 8).pc = base + BitVec.ofNat 64 840 := by
      rw [nextT.pc, vPC, BitVec.add_assoc]
      rfl
    have check : checkStraightLine blockProgram 840 groupLatch = true := by decide +kernel
    obtain ⟨latchEvents, latchA⟩ := fragment_replay check siteS (x'.keeps_code (groupWordsCode_good 8 (by decide)) ts)
      (finS.status.trans liveS)
    obtain ⟨_, latchB⟩ := fragment_replay check siteT (y'.keeps_code (groupWordsCode_good 8 (by decide)) tt)
      (finT.status.trans liveT)
    have same : PublicRegisters [15#5] (eightRoundRun u 8) (eightRoundRun v 8) :=
      ⟨siteS.trans siteT.symm, nextS.stack.trans (sp'.trans nextT.stack.symm), by
        intro which member
        simp only [List.mem_singleton] at member
        subst which
        exact nextS.counter.trans (p.counter.trans (q.counter.symm.trans nextT.counter.symm))⟩
    have equal := groupLatch_public latchA latchB same
    exact ⟨before ++ (mid ++ latchEvents), x.append (x'.append latchA), y.append (y'.append (equal.symm ▸ latchB))⟩

end Crypto.SHA512Block.ARM64
