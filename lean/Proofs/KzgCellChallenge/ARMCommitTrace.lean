import Proofs.KzgCellChallenge.ARMPrepareTrace

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

theorem just_table (s : State)
    (read : s.mem.canRead (s.readReg64 .x20 + 8#64) 8 = true) :
    let next := runDecoded (loadCommitment.take 1) s
    next.readReg64 .x9 = tableAddress s ∧ next.pc = s.pc + 4#64 ∧ next.sp = s.sp ∧
      next.status = s.status ∧ next.readReg64 .x25 = s.readReg64 .x25 := by
  simp (config := {decide := true}) [loadCommitment, tableAddress, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write] at read ⊢
  simp [read]

private theorem two_registers {s t : State} {x y : Reg}
    (left : s.readReg64 x = t.readReg64 x) (right : s.readReg64 y = t.readReg64 y) :
    RegistersAgree [x, y] s t := by
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact left
  · exact right

private theorem one_register {s t : State} {r : Reg} (h : s.readReg64 r = t.readReg64 r) :
    RegistersAgree [r] s t := by
  intro j member
  have same : j = r := by simpa using member
  subst j
  exact h

theorem commitment_body_public (image : Image) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (request : s.readReg64 .x20 = t.readReg64 .x20)
    (table : tableAddress s = tableAddress t) (index : s.readReg64 .x25 = t.readReg64 .x25)
    (pointer : commitmentAddress s = commitmentAddress t) (dest : s.readReg64 .x24 = t.readReg64 .x24)
    (runningS : s.status = .Running) (runningT : t.status = .Running)
    (holdsS : CommitmentReady s) (holdsT : CommitmentReady t) :
    decodedEvents commitmentBody s = decodedEvents commitmentBody t := by
  have s0 := just_table s holdsS.loadTable
  have t0 := just_table t holdsT.loadTable
  have s1 := load_commitment s holdsS.loadTable holdsS.loadPointer
  have t1 := load_commitment t holdsT.loadTable holdsT.loadPointer
  have s2 := copy48_effect _ holdsS.copy
  have t2 := copy48_effect _ holdsT.copy
  have s3 := advance_effect .commitments (runDecoded copyFixed48 (runDecoded loadCommitment s))
  have t3 := advance_effect .commitments (runDecoded copyFixed48 (runDecoded loadCommitment t))
  have first := straight_public (image := image) (off := 136) (count := 1)
    (code := loadCommitment.take 1) (publicRegs := [.x20])
    (by cases image <;> decide +kernel) (by cases image <;> decide +kernel)
    pc sp (one_register request) (s0.2.2.2.1.trans runningS) (t0.2.2.2.1.trans runningT)
  have l0 := s0.2.1.trans ((congrArg (· + 4#64) pc).trans t0.2.1.symm)
  have ps0 := s0.2.2.1.trans (sp.trans t0.2.2.1.symm)
  have sameTable := s0.1.trans (table.trans t0.1.symm)
  have sameIndex := s0.2.2.2.2.trans (index.trans t0.2.2.2.2.symm)
  have second := straight_public (image := image) (off := 140) (count := 1)
    (code := loadCommitment.drop 1) (publicRegs := [.x9, .x25])
    (by cases image <;> decide +kernel) (by cases image <;> decide +kernel)
    l0 ps0 (two_registers sameTable sameIndex)
    (show (runDecoded _ (runDecoded _ s)).status = .Running from s1.2.2.2.2.1.trans runningS)
    (show (runDecoded _ (runDecoded _ t)).status = .Running from t1.2.2.2.2.1.trans runningT)
  have readyPc := s1.2.2.1.trans ((congrArg (· + 8#64) pc).trans t1.2.2.1.symm)
  have readyStack := s1.2.2.2.1.trans (sp.trans t1.2.2.2.1.symm)
  have sameSource := s1.1.trans (pointer.trans t1.1.symm)
  have sameDest := (s1.2.2.2.2.2 .x24 (by decide)).trans (dest.trans (t1.2.2.2.2.2 .x24 (by decide)).symm)
  have third := straight_public (image := image) (off := 144) (count := 6) (code := copyFixed48)
    (publicRegs := [.x9, .x24]) (exact_fixed_copies image).1 (by cases image <;> decide +kernel)
    readyPc readyStack (two_registers sameSource sameDest)
    (s2.2.2.2.1.trans (s1.2.2.2.2.1.trans runningS)) (t2.2.2.2.1.trans (t1.2.2.2.2.1.trans runningT))
  have tailPc := s2.1.trans ((congrArg (· + 24#64) readyPc).trans t2.1.symm)
  have tailStack := s2.2.2.1.trans (readyStack.trans t2.2.2.1.symm)
  have fourth := straight_public (image := image) (off := 168) (count := 3) (code := advance .commitments)
    (publicRegs := []) (exact_advances image).1 (by cases image <;> decide +kernel)
    tailPc tailStack (by simp [RegistersAgree])
    (s3.live.trans (s2.2.2.2.1.trans (s1.2.2.2.2.1.trans runningS)))
    (t3.live.trans (t2.2.2.2.1.trans (t1.2.2.2.2.1.trans runningT)))
  unfold commitmentBody
  simp only [decodedEvents_append, run_append, third, fourth]
  have segment : loadCommitment = loadCommitment.take 1 ++ loadCommitment.drop 1 := rfl
  have addressTrace : decodedEvents loadCommitment s = decodedEvents loadCommitment t := by
    rw [segment, decodedEvents_append, decodedEvents_append, first, second]
  rw [addressTrace]


theorem shared_pointers {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) (i : Nat) (inA : i < a.args.commitments.size) (inB : i < b.args.commitments.size) :
    a.request.pointers[i] = b.request.pointers[i] := by
  have point := congrArg (fun points : List Word => points[i]?) same.pointers
  change a.request.pointers.toList[i]? = b.request.pointers.toList[i]? at point
  have la : i < a.request.pointers.toList.length := by simpa using inA
  have lb : i < b.request.pointers.toList.length := by simpa using inB
  rw [List.getElem?_eq_getElem la, List.getElem?_eq_getElem lb] at point
  exact Option.some.inj point

private theorem commitment_table {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (view : SharedView c s) (request : s.readReg64 .x20 = c.request.base) :
    tableAddress s = c.request.table := by
  have result := request_register_word view request 1
  exact result

theorem commitment_loop_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {s t : State} (startA : WorkspaceStart a s) (startB : WorkspaceStart b t)
    (passes : Nat) (within : passes ≤ a.args.commitments.size) :
    commitmentLoopEvents s passes = commitmentLoopEvents t passes := by
  induction passes with
  | zero => rfl
  | succ n ih =>
    let left := commitmentTurns n s
    let right := commitmentTurns n t
    let afterL := runDecoded (test .commitments) left
    let afterR := runDecoded (test .commitments) right
    have l := commitments_prefix startA n (by omega)
    have r := commitments_prefix startB n (by rw [← same.commitmentCount]; omega)
    have pc : left.pc = right.pc := l.pc.trans r.pc.symm
    have stack : left.sp = right.sp := l.stack.trans ((congrArg (· - 96#64) same.stack).trans r.stack.symm)
    have guard := guard_public .commitments left right pc stack (l.index.trans r.index.symm)
      (l.limit.trans ((congrArg (BitVec.ofNat 64) same.commitmentCount).trans r.limit.symm))
    have past := ih (by omega)
    change commitmentLoopEvents s n ++ decodedEvents (test .commitments) left ++ decodedEvents commitmentBody afterL =
      commitmentLoopEvents t n ++ decodedEvents (test .commitments) right ++ decodedEvents commitmentBody afterR
    rw [past, guard]
    have testL := loop_test .commitments left
    have testR := loop_test .commitments right
    have keepL (reg : Reg) : afterL.readReg64 reg = left.readReg64 reg := by
      simp only [afterL, Arm64.State.readReg64, testL.2.2.1, testL.2.2.2.1]
    have keepR (reg : Reg) : afterR.readReg64 reg = right.readReg64 reg := by
      simp only [afterR, Arm64.State.readReg64, testR.2.2.1, testR.2.2.2.1]
    have viewL : SharedView a afterL := ⟨
      fun p => by rw [show afterL.mem = left.mem from testL.2.1]; exact l.view.permissions p,
      fun p h => by rw [show afterL.mem = left.mem from testL.2.1]; exact l.view.cells p h,
      fun p bytes h => by rw [show afterL.mem = left.mem from testL.2.1]; exact l.view.readable p bytes h⟩
    have viewR : SharedView b afterR := ⟨
      fun p => by rw [show afterR.mem = right.mem from testR.2.1]; exact r.view.permissions p,
      fun p h => by rw [show afterR.mem = right.mem from testR.2.1]; exact r.view.cells p h,
      fun p bytes h => by rw [show afterR.mem = right.mem from testR.2.1]; exact r.view.readable p bytes h⟩
    have requestL := (keepL .x20).trans l.request
    have requestR := (keepR .x20).trans r.request
    have indexL := (keepL .x25).trans l.index
    have indexR := (keepR .x25).trans r.index
    have dstL := (keepL .x24).trans l.cursor
    have dstR := (keepR .x24).trans r.cursor
    have insideL : n < a.args.commitments.size := by omega
    have insideR : n < b.args.commitments.size := by rw [← same.commitmentCount]; omega
    obtain ⟨grantL, srcL⟩ := commitment_ready viewL requestL ⟨n, insideL⟩ indexL dstL
    obtain ⟨grantR, srcR⟩ := commitment_ready viewR requestR ⟨n, insideR⟩ indexR dstR
    have src := srcL.trans ((shared_pointers same n insideL insideR).trans srcR.symm)
    have dest : afterL.readReg64 .x24 = afterR.readReg64 .x24 := by
      rw [dstL, dstR, commitmentDest, commitmentDest, same.work]
    have hasTable := (commitment_table viewL requestL).trans (same.table.trans
      (commitment_table viewR requestR).symm)
    have body := commitment_body_public image afterL afterR
      ((commitment_guard l insideL).trans (commitment_guard r insideR).symm)
      (testL.2.2.2.1.trans (stack.trans testR.2.2.2.1.symm))
      (requestL.trans (same.request.trans requestR.symm)) hasTable (indexL.trans indexR.symm)
      src dest (testL.2.2.2.2.trans l.running) (testR.2.2.2.2.trans r.running) grantL grantR
    rw [body]

end Crypto.Kzg.CellChallenge.ARM64
