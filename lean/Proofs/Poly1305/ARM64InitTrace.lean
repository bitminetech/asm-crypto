import Proofs.Poly1305.ARM64Replay

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

structure SameHelperAddresses (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  state : s.readReg64 .x0 = t.readReg64 .x0
  key : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr

theorem init_arguments_after (i : Arm64.Instr)
    (member : i ∈ initLoad ++ initClamp ++ initStores) (u : Arm64.State)
    (live : (execute i u).status = .Running) :
    (execute i u).sp = u.sp ∧ (execute i u).readReg64 .x0 = (if i = .moveWide .W64 .MOVZ .x0 0 0 then 0 else u.readReg64 .x0) ∧
      (execute i u).readReg64 .x1 = u.readReg64 .x1 ∧ (execute i u).readReg64 .lr = u.readReg64 .lr := by
  simp only [initLoad, initClamp, initStores, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp (config := {decide := true}) [execute, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.evalLogical, Arm64.evalAddSub, Arm64.execLdp, Arm64.execStr, Arm64.execStp,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x4,
    Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.lr] at *
  all_goals repeat' split at live
  all_goals simp_all

private theorem advance_public (i : Arm64.Instr) (member : i ∈ initLoad ++ initClamp ++ initStores)
    (s t : Arm64.State) (addresses : SameHelperAddresses s t)
    (liveS : (execute i s).status = .Running) (liveT : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t ∧ SameHelperAddresses (execute i s) (execute i t) := by
  have seq : sequentialInstruction i = true := by
    have all : (initLoad ++ initClamp ++ initStores).all sequentialInstruction = true := by decide +kernel
    exact List.all_eq_true.mp all i member
  have pcS := sequential_pc i seq s liveS
  have pcT := sequential_pc i seq t liveT
  have pcNext : (execute i s).pc = (execute i t).pc := pcS.trans ((congrArg (· + 4#64) addresses.pc).trans pcT.symm)
  obtain ⟨spS, stateS, keyS, linkS⟩ := init_arguments_after i member s liveS
  obtain ⟨spT, stateT, keyT, linkT⟩ := init_arguments_after i member t liveT
  have spNext := spS.trans (addresses.sp.trans spT.symm)
  have stateAfter : (execute i s).readReg64 .x0 = (execute i t).readReg64 .x0 := by
    rw [stateS, stateT, addresses.state]
  refine ⟨?_, ⟨pcNext, spNext, stateAfter,
    keyS.trans (addresses.key.trans keyT.symm), linkS.trans (addresses.link.trans linkT.symm)⟩⟩
  change InstructionObservation.mk s.pc (execute i s).pc s.sp (execute i s).sp (dataAccesses i s) =
    InstructionObservation.mk t.pc (execute i t).pc t.sp (execute i t).sp (dataAccesses i t)
  rw [addresses.pc, pcNext, addresses.sp, spNext]
  congr 1
  have state := addresses.state
  have key := addresses.key
  simp only [initLoad, initClamp, initStores, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals simp_all [dataAccesses, Arm64.evalAddrMode, Arm64.Reg.x0, Arm64.Reg.x1]

private theorem Replay.cons_events {image : Arm64.Program} {s out : Arm64.State} {i : Arm64.Instr}
    {tail : List Arm64.Instr} {obs : List InstructionObservation}
    (run : Replay image s (i :: tail) obs out) :
    ∃ later, obs = instructionObservation i s :: later ∧ Replay image (execute i s) tail later out := by
  cases run with
  | step _ _ _ rest => exact ⟨_, rfl, rest⟩

theorem straight_line_trace {image : Arm64.Program} {code : List Arm64.Instr} {s t outS outT : Arm64.State}
    {left right : List InstructionObservation}
    {body : List Arm64.Instr}
    (advance : ∀ i ∈ body, ∀ a b, SameHelperAddresses a b →
      (execute i a).status = .Running → (execute i b).status = .Running →
      instructionObservation i a = instructionObservation i b ∧ SameHelperAddresses (execute i a) (execute i b))
    (one : Replay image s code left outS) (other : Replay image t code right outT)
    (addresses : SameHelperAddresses s t)
    (beforeReturn : ∀ i ∈ code.dropLast, i ∈ body)
    (last : code.getLast? = some (.ret .lr) ∨ code = []) : left = right := by
  induction one generalizing t right outT with
  | nil => cases other; rfl
  | @step a outA i tail obsA _ _ _ restA ih =>
    obtain ⟨obsB, rfl, restB⟩ := other.cons_events
    cases tail with
    | nil =>
      have ret : i = .ret .lr := by simpa using last
      subst i
      cases restA
      cases restB
      simp [instructionObservation, Arm64.execInstWithSvc, dataAccesses, addresses.pc, addresses.sp, addresses.link]
    | cons j tail =>
      have head : i ∈ body := beforeReturn i (by simp)
      obtain ⟨obs, same⟩ := advance i head a t addresses restA.running restB.running
      have later := ih restB same (fun k hk => beforeReturn k (by simpa using Or.inr hk)) (by simpa using last)
      rw [obs, later]

theorem init_public_trace {base : Word} {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (one : Replay (initImage base) s initProgram left outS) (other : Replay (initImage base) t initProgram right outT)
    (addresses : SameHelperAddresses s t) : left = right := by
  apply straight_line_trace advance_public one other addresses
  · have beforeReturn : initProgram.dropLast = initLoad ++ initClamp ++ initStores := by decide +kernel
    intro i hi
    exact beforeReturn ▸ hi
  · exact .inl rfl

end Crypto.Poly1305.ARM64
