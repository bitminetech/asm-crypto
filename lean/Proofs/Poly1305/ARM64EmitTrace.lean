import Proofs.Poly1305.ARM64InitTrace
import Proofs.Poly1305.ARM64Emit
import Proofs.ARM64.ImportedABI

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

abbrev emitImage := routineImage emitInstructions

theorem emit_image_checked : checkStraightLine emitImage 0 emitProgram = true := by decide +kernel

theorem emit_replay {base : Word} (s : Arm64.State) (entry : EmitMemory s)
    (code : (emitImage base).CodeLoaded s.mem) (pc : s.pc = base) (running : s.status = .Running) :
    ∃ events, Replay (emitImage base) s emitProgram events (runDecoded emitProgram s) := by
  exact fragment_replay emit_image_checked (by simpa using pc) code ((emit_execute s entry).2.2.trans running)

@[local simp] private theorem sp_set_pstate (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).sp = s.sp := by cases s; rfl

@[local simp] private theorem sp_set_mem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).sp = s.sp := by cases s; rfl

theorem emit_arguments_after (i : Arm64.Instr)
    (member : i ∈ emitLoad ++ emitReduce ++ emitStores ++ [emitStatus])
    (u : Arm64.State) (live : (execute i u).status = .Running) :
    (execute i u).sp = u.sp ∧
      (execute i u).readReg64 .x0 = (if i = emitStatus then 0 else u.readReg64 .x0) ∧
      (execute i u).readReg64 .x1 = u.readReg64 .x1 ∧ (execute i u).readReg64 .lr = u.readReg64 .lr := by
  simp only [emitLoad, emitReduce, emitStores, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [emitStatus, execute, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execLogicalImm, Arm64.execCondSelect,
    Arm64.evalLogical, Arm64.evalAddSub, Arm64.execLdr, Arm64.execLdp, Arm64.execStp,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.lr] at live ⊢
  all_goals repeat' split at live
  all_goals simp_all

private theorem advance_public (i : Arm64.Instr) (member : i ∈ emitLoad ++ emitReduce ++ emitStores ++ [emitStatus])
    (s t : Arm64.State) (addresses : SameHelperAddresses s t)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ SameHelperAddresses (execute i s) (execute i t) := by
  have seq : sequential i = true := by
    have all : (emitLoad ++ emitReduce ++ emitStores ++ [emitStatus]).all sequential = true := by decide +kernel
    exact List.all_eq_true.mp all i member
  have pcS := linear_pc i seq s liveS
  have pcT := linear_pc i seq t liveT
  have pcNext : (execute i s).pc = (execute i t).pc := pcS.trans ((congrArg (· + 4#64) addresses.pc).trans pcT.symm)
  obtain ⟨spS, stateS, keyS, linkS⟩ := emit_arguments_after i member s liveS
  obtain ⟨spT, stateT, keyT, linkT⟩ := emit_arguments_after i member t liveT
  have stateAfter : (execute i s).readReg64 .x0 = (execute i t).readReg64 .x0 := by
    rw [stateS, stateT, addresses.state]
  have spNext := spS.trans (addresses.sp.trans spT.symm)
  refine ⟨?_, ⟨pcNext, spNext, stateAfter,
    keyS.trans (addresses.key.trans keyT.symm), linkS.trans (addresses.link.trans linkT.symm)⟩⟩
  change InstructionObservation.mk s.pc (execute i s).pc s.sp (execute i s).sp (dataAccesses i s) =
    InstructionObservation.mk t.pc (execute i t).pc t.sp (execute i t).sp (dataAccesses i t)
  rw [addresses.pc, pcNext, addresses.sp, spNext]
  congr 1
  have state := addresses.state
  have key := addresses.key
  simp only [emitLoad, emitReduce, emitStores, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp_all [emitStatus, dataAccesses, Arm64.evalAddrMode, Arm64.Reg.x0, Arm64.Reg.x1]

theorem emit_public_trace {base : Word} {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (one : Replay (emitImage base) s emitProgram left outS) (other : Replay (emitImage base) t emitProgram right outT)
    (addresses : SameHelperAddresses s t) : left = right := by
  apply straight_line_trace advance_public one other addresses
  · have beforeReturn : emitProgram.dropLast = emitLoad ++ emitReduce ++ emitStores ++ [emitStatus] := by decide +kernel
    intro i hi
    exact beforeReturn ▸ hi
  · exact .inl rfl

theorem emit_step_abi (i : Arm64.Instr) (member : i ∈ emitProgram) (s : Arm64.State)
    (running : (execute i s).status = .Running) : ModeledCPUABI s (execute i s) := by
  have distinct : ∀ j : Fin 13, let r := BitVec.ofNat 5 (18 + j.val);
      r ≠ 0#5 ∧ r ≠ 2#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 31#5 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext j
    obtain ⟨h0, h2, h3, h4, h5, h6, h7, h31⟩ := distinct j
    simp only [emitProgram, emitLoad, emitReduce, emitWrite, emitStores, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    repeat' rcases member with rfl | member
    all_goals simp (config := {decide := true}) [emitStatus, execute, nonvolatile, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.execLdp, Arm64.execLdr, Arm64.execStp, Arm64.execAddSubImm, Arm64.execAddSubCarry,
      Arm64.execLogicalImm, Arm64.execCondSelect, Arm64.evalAddSub, Arm64.State.writeReg,
      Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5,
      Arm64.Reg.x6, Arm64.Reg.x7, h0, h2, h3, h4, h5, h6, h7, h31] at running ⊢
    all_goals repeat' split at running
    all_goals simp_all
  all_goals
    simp only [emitProgram, emitLoad, emitReduce, emitWrite, emitStores, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [emitStatus, execute, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.execLdp,
    Arm64.execLdr, Arm64.execStp, Arm64.execAddSubImm, Arm64.execAddSubCarry, Arm64.execLogicalImm,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.execCondSelect, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.setPState, Arm64.Reg.x0,
    Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7] at running ⊢
  all_goals repeat' split at running
  all_goals simp_all [Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem]

theorem emit_abi {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay image s code events out)
    (belongs : ∀ i ∈ code, i ∈ emitProgram) : ModeledCPUABI s out := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @step before _ i _ _ _ _ _ later ih =>
    have first := emit_step_abi i (belongs i (by simp)) before later.running
    have after := ih (fun op hit => belongs op (List.mem_cons_of_mem _ hit))
    exact ⟨after.nonvolatile.trans first.nonvolatile, after.stack.trans first.stack,
      after.vectors.trans first.vectors, after.fpsr.trans first.fpsr, after.threadPointer.trans first.threadPointer⟩

end Crypto.Poly1305.ARM64
