import Proofs.KzgBitReversal.ARM64ExchangeTrace

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses InstructionObservation)
open Crypto.KzgCellIndices.ARM64 (observations observation)
open Crypto.ChaCha20.ARM64 (execute)

def scalarSites : List Arm64.Instr := [zeroSize] ++ finish ++ setup ++ indexPair ++ addresses ++ advance

def scalarNext (i : Arm64.Instr) : Bool :=
  Crypto.Poly1305.ARM64.sequential i || decide (i = variableShift)

abbrev NoData (i : Arm64.Instr) : Prop :=
  ∀ s : Arm64.State, (execute i s).sp = s.sp ∧ (execute i s).status = s.status ∧ dataAccesses i s = []

private theorem scalar_no_data (i : Arm64.Instr) (site : i ∈ scalarSites) : NoData i := by
  simp only [scalarSites, finish, setup, indexPair, addresses, advance, List.append_assoc, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    intro s
    simp (config := {decide := true}) [clearStatus, zeroSize, execute, Arm64.execInstWithSvc, Arm64.execDataProc1,
      Arm64.execDataProc2, Arm64.execDataProc3, Arm64.execAddSubImm, Arm64.execAddSubShift,
      Arm64.execMoveWide, Arm64.execLogicalShift, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.State.setPState, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.lr, dataAccesses]
    try (split <;> simp)

private theorem scalar_next_pc (i : Arm64.Instr) (valid : scalarNext i = true) (s : Arm64.State)
    (running : (execute i s).status = .Running) : (execute i s).pc = s.pc + 4#64 := by
  rcases (show Crypto.Poly1305.ARM64.sequential i = true ∨ i = variableShift by
    simpa only [scalarNext, Bool.or_eq_true, decide_eq_true_eq] using valid) with sequential | rfl
  · exact Crypto.Poly1305.ARM64.linear_pc i sequential s running
  · change (runDecoded [variableShift] s).pc = _
    rw [shift_effect]
    rfl

def scalarTrace (sp endPC : Word) : Nat → Word → List InstructionObservation
  | 0, _ => []
  | 1, pc => [observation pc endPC sp]
  | n + 2, pc => observation pc (pc + 4) sp :: scalarTrace sp endPC (n + 1) (pc + 4)

theorem scalar_observes (code : List Arm64.Instr) (s : Arm64.State)
    (forms : ∀ i ∈ code, i ∈ scalarSites) (linear : (code.take (code.length - 1)).all scalarNext = true)
    (live : s.status = .Running) :
    observations code s = scalarTrace s.sp (runDecoded code s).pc code.length s.pc := by
  induction code generalizing s with
  | nil => rfl
  | cons i code ih =>
    obtain ⟨stack, status, memory⟩ := scalar_no_data i (forms i List.mem_cons_self) s
    let next := execute i s
    cases code with
    | nil =>
      simp [observations, scalarTrace, observation, instructionObservation, execute, runDecoded,
        show (Arm64.execInstWithSvc Arm64.noSyscalls i s).sp = _ from stack, memory]
    | cons j rest =>
      have canContinue : scalarNext i = true ∧ ((j :: rest).take ((j :: rest).length - 1)).all scalarNext = true := by
        simpa only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, List.all_cons,
          Bool.and_eq_true] using linear
      have nextPC := scalar_next_pc i canContinue.1 s (status.trans live)
      have restForms : ∀ i ∈ j :: rest, i ∈ scalarSites :=
        fun k member => forms k (List.mem_cons_of_mem _ member)
      change instructionObservation i s :: observations (j :: rest) next = _
      rw [ih next restForms canContinue.2 (status.trans live)]
      change instructionObservation i s :: scalarTrace next.sp (runDecoded (j :: rest) next).pc
        (j :: rest).length next.pc = _
      rw [show next.sp = _ from stack, show next.pc = _ from nextPC]
      simp only [scalarTrace, observation, instructionObservation, show (Arm64.execInstWithSvc
        Arm64.noSyscalls i s).pc = _ from nextPC, show (Arm64.execInstWithSvc
        Arm64.noSyscalls i s).sp = _ from stack, memory]
      rfl

theorem guard_trace (s : Arm64.State) (live : s.status = .Running) :
    observations [zeroSize] s = scalarTrace s.sp
      (if s.readReg64 .x2 = 0#64 then s.pc + 88 else s.pc + 4) 1 s.pc := by
  rw [scalar_observes _ s (by intro i h; obtain rfl := List.mem_singleton.mp h; simp [scalarSites]) (by decide) live, (skip_effect s).1]
  rfl

theorem setup_trace (s : Arm64.State) (bits : Nat) (nonzero : 0 < bits) (fits : bits < 64)
    (length : s.readReg64 .x1 = BitVec.ofNat 64 (2 ^ bits)) (live : s.status = .Running) :
    observations setup s = scalarTrace s.sp (s.pc + 12) 3 s.pc := by
  rw [scalar_observes _ s (by intro i h; simp [scalarSites, h]) (by decide +kernel) live,
    (setup_effect s bits nonzero fits length).2.2.1]
  rfl

theorem index_trace {bits : Nat} (s : Arm64.State) (i : Index bits) (positive : 0 < bits) (fits : bits < 64)
    (counter : s.readReg64 .x10 = BitVec.ofNat 64 i.val) (shift : s.readReg64 .x9 = BitVec.ofNat 64 (64 - bits))
    (live : s.status = .Running) :
    observations indexPair s = scalarTrace s.sp
      (if i.val < (reversed bits i).val then s.pc + 16 else s.pc + 60) 4 s.pc := by
  rw [scalar_observes _ s (by intro i h; simp [scalarSites, h]) (by decide +kernel) live,
    (index_effect s bits positive fits i counter shift).2.1]
  rfl

theorem address_trace (s : Arm64.State) (live : s.status = .Running) :
    observations addresses s = scalarTrace s.sp (s.pc + 20) 5 s.pc := by
  rw [scalar_observes _ s (by intro i h; simp [scalarSites, h]) (by decide +kernel) live, (addresses_effect s).2.2.2.1]
  rfl

theorem advance_trace (s : Arm64.State) (live : s.status = .Running) :
    observations advance s = scalarTrace s.sp
      (if (s.readReg64 .x10 + 1#64).toNat < (s.readReg64 .x1).toNat then s.pc - 60 else s.pc + 12) 3 s.pc := by
  rw [scalar_observes _ s (by intro i h; simp [scalarSites, h]) (by decide +kernel) live, (advance_effect s).2.1]
  rfl

theorem return_trace (s : Arm64.State) (live : s.status = .Running) :
    observations finish s = scalarTrace s.sp (s.readReg64 .lr) 2 s.pc := by
  rw [scalar_observes _ s (by intro i h; simp [scalarSites, h]) (by decide +kernel) live]
  simp [finish, clearStatus, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, Arm64.Reg.x0]

end Crypto.KzgBitReversal.ARM64
