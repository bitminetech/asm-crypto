import Proofs.ARM64.SHALocality
import Proofs.ARM64.ImportedCellFrame
import Proofs.ARM64.ImportedStrictReadTrace

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (CPUProjection CellsOnRange SameCellsOn canExec_cells_eq locality_state_of_projection)

private theorem fetch_agrees (base pc : BitVec 64) (m n : Arm64.Memory) (cells : CellsOnRange m n pc 4) :
    (program base).fetchMem m pc = (program base).fetchMem n pc := by
  have bytes : m.read32 pc = n.read32 pc := Crypto.ARM64.Imported.read32_of_cells pc (fun i => cells i.val i.isLt)
  rw [Arm64.Program.fetchMem, Arm64.Program.fetchMem, canExec_cells_eq m n pc 4 cells, bytes]

private theorem projection_pc {s t : Arm64.State} (agree : CPUProjection s = CPUProjection t) :
    s.pc = t.pc := by
  have h := congrArg Arm64.State.pc agree
  exact h

private theorem projection_live {s t : Arm64.State} (agree : CPUProjection s = CPUProjection t) :
    s.status = t.status := by
  have h := congrArg Arm64.State.status agree
  exact h

private theorem dataAccesses_projected (i : Arm64.Instr) (s t : Arm64.State)
    (agree : CPUProjection s = CPUProjection t) : dataAccesses i s = dataAccesses i t := by
  rw [locality_state_of_projection s t agree]
  cases i <;> rfl

private theorem observation_agrees (base : BitVec 64) (s t : Arm64.State) (i : Arm64.Instr)
    (before : CPUProjection s = CPUProjection t)
    (after : CPUProjection ((program base).evalInst i s) = CPUProjection ((program base).evalInst i t)) :
    observe base s i = observe base t i := by
  simp only [observe, projection_pc before, projection_pc after, dataAccesses_projected i s t before]
  have sp := congrArg Arm64.State.sp before
  have nextSP := congrArg Arm64.State.sp after
  change s.sp = t.sp at sp
  change ((program base).evalInst i s).sp = ((program base).evalInst i t).sp at nextSP
  rw [sp,nextSP]

structure Environment (P : BitVec 64 → Prop) where
  resume : Nat → Arm64.State → Arm64.State
  registers : ∀ tick s, CPUProjection s = CPUProjection (resume tick s)
  protectedCells : ∀ tick s, SameCellsOn P s.mem (resume tick s).mem

def runScheduled (base : BitVec 64) {P : BitVec 64 → Prop} (env : Environment P) :
    Nat → Nat → Arm64.State → Option (Arm64.State × List Event)
  | 0, _, _ => none
  | n + 1, tick, s => do
    let current := env.resume tick s
    if current.status ≠ .Running then none else do
      let i ← (program base).fetchMem current.mem current.pc
      let after := (program base).evalInst i current
      if isReturn i then
        return (after, [observe base current i])
      else
        let (out, trace) ← runScheduled base env n (tick+1) after
        return (out, observe base current i :: trace)

def Environment.serial (P : BitVec 64 → Prop) : Environment P where
  resume _ s := s
  registers _ _ := rfl
  protectedCells _ _ _ _ := rfl

theorem runScheduled_serial (base : BitVec 64) (P : BitVec 64 → Prop)
    (fuel tick : Nat) (s : Arm64.State) :
    runScheduled base (Environment.serial P) fuel tick s = runObserved base fuel s := by
  induction fuel generalizing tick s with
  | zero => rfl
  | succ n ih =>
    simp only [runScheduled, Environment.serial, runObserved]
    split
    · rfl
    · cases h : (program base).fetchMem s.mem s.pc with
      | none => simp [h]
      | some i =>
        have rest := ih (tick+1) ((program base).evalInst i s)
        simp only [Environment.serial] at rest
        simp [rest]

def Footprint (P : BitVec 64 → Prop) (events : List Event) : Prop :=
  ∀ e ∈ events,
    (∀ j < 4, P (e.observation.pc + BitVec.ofNat 64 j)) ∧
    (∀ a ∈ e.observation.accesses, ∀ j < a.bytes, P (a.address + BitVec.ofNat 64 j))

set_option maxRecDepth 16384 in
private theorem local_eval (base : BitVec 64) (i : Arm64.Instr) (s : Arm64.State)
    (local_ : localInstruction i = true) :
    (program base).evalInst i s = Arm64.execInstWithSvc Arm64.noSyscalls i s := by
  cases i <;> simp only [localInstruction, isSimdPure, Bool.false_eq_true] at local_
  all_goals rfl

private theorem replay_step {base : BitVec 64} {P : BitVec 64 → Prop} {i : Arm64.Instr}
    {s t : Arm64.State} (running : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
    (local_ : localInstruction i = true) (env : Environment P) (tick : Nat)
    (cpu : CPUProjection s = CPUProjection t) (same : SameCellsOn P s.mem t.mem)
    (within : Footprint P [observe base s i]) :
    let current := env.resume tick t
    let a := (program base).evalInst i s
    let b := (program base).evalInst i current
    current.status = .Running ∧ (program base).fetchMem current.mem current.pc = some i ∧
    observe base current i = observe base s i ∧
    CPUProjection a = CPUProjection b ∧ SameCellsOn P a.mem b.mem := by
  let current := env.resume tick t
  have currentCPU : CPUProjection s = CPUProjection current := cpu.trans (env.registers tick t)
  have currentMem : SameCellsOn P s.mem current.mem := fun p hp =>
    (same p hp).trans (env.protectedCells tick t p hp)
  have scope := within (observe base s i) (by simp)
  have fetchRange : CellsOnRange s.mem current.mem s.pc 4 := fun j hj => currentMem _ (scope.1 j hj)
  have fetchNow : (program base).fetchMem current.mem current.pc = some i := by
    rw [← projection_pc currentCPU, ← fetch_agrees base s.pc s.mem current.mem fetchRange]
    exact fetched
  have localMem := instruction_projected_locality P i local_ s current currentCPU currentMem scope.2
  have next : CPUProjection ((program base).evalInst i s) = CPUProjection ((program base).evalInst i current) ∧
      SameCellsOn P ((program base).evalInst i s).mem ((program base).evalInst i current).mem := by
    simpa only [local_eval base i _ local_] using localMem
  exact ⟨(projection_live currentCPU).symm.trans running, fetchNow,
    (observation_agrees base s current i currentCPU next.1).symm, next⟩

/-- The actual resumed CPU executes the same events when the serial trace is
inside the caller footprint. The environment may change all other cells
and the non-CPU scheduling state before each instruction. -/
theorem ObservedSteps.run_scheduled {base s out events} (ran : ObservedSteps base s out events true)
    {P : BitVec 64 → Prop} (inside : Footprint P events) (env : Environment P) (tick : Nat)
    (t : Arm64.State) (cpu : CPUProjection s = CPUProjection t) (same : SameCellsOn P s.mem t.mem) :
    ∃ result, runScheduled base env events.length tick t = some (result, events) ∧
      CPUProjection out = CPUProjection result ∧ SameCellsOn P out.mem result.mem := by
  generalize h : true = stopped at ran
  induction ran generalizing tick t with
  | done => contradiction
  | @step s out i trace returned running fetched local_ continue_ rest ih =>
    have top : Footprint P [observe base s i] := by
      intro e member; exact inside e (by simp [List.mem_singleton.mp member])
    obtain ⟨live, fetch, obs, after, mem⟩ := replay_step running fetched local_ env tick cpu same top
    obtain ⟨result,path,resultCPU,resultMem⟩ := ih (fun e he => inside e (List.mem_cons_of_mem _ he))
      (tick+1) _ after mem h
    refine ⟨result, ?_, resultCPU, resultMem⟩
    rw [List.length_cons, runScheduled]
    simp [live, fetch, obs, continue_, path]
  | @ret s i running fetched local_ returned =>
    obtain ⟨live, fetch, obs, after, mem⟩ := replay_step running fetched local_ env tick cpu same inside
    exact ⟨_, by simp [runScheduled, live, fetch, obs, returned], after, mem⟩

theorem ObservedSteps.running_before_return {base s out events}
    (ran : ObservedSteps base s out events true) : s.status = .Running := by
  cases ran <;> assumption

private theorem single_footprint {base s i} {P : BitVec 64 → Prop}
    (fetched : (program base).fetchMem s.mem s.pc = some i)
    (local_ : localInstruction i = true)
    (after : ((program base).evalInst i s).status = .Running)
    (missing : ∀ p, ¬ P p → s.mem.perm p = none) :
    Footprint P [observe base s i] := by
  intro e member
  have same := List.mem_singleton.mp member
  subst e
  · constructor
    · intro j hj
      change P (s.pc + BitVec.ofNat 64 j)
      have ok : s.mem.canExec s.pc 4 = true := by
        unfold Arm64.Program.fetchMem at fetched
        repeat' split at fetched
        all_goals first | contradiction | simp_all
      have guard : s.mem.allPerm (·.x) s.pc 4 = true := ok
      have check := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) s.pc 4).mp guard j hj
      by_contra outside
      rw [missing _ outside] at check
      contradiction
    · intro access belongs j hj
      have allowed := instruction_accesses_allowed i local_ s (by simpa only [local_eval base i s local_] using after) access belongs
      have bounded := Crypto.ARM64.Imported.allowed_within_footprint P P s.mem.perm s.mem (fun _ => rfl)
        (fun p grant => by_contra fun outside => by rw [missing p outside] at grant; contradiction)
        (fun p grant => by_contra fun outside => by rw [missing p outside] at grant; contradiction)
        access allowed j hj
      split at bounded <;> exact bounded

theorem ObservedSteps.footprint_of_permissions {base s out events} {P : BitVec 64 → Prop}
    (ran : ObservedSteps base s out events true) (running : out.status = .Running)
    (missing : ∀ p, ¬ P p → s.mem.perm p = none) : Footprint P events := by
  generalize h : true = returned at ran
  induction ran with
  | done => contradiction
  | @step s out i trace returned live fetched local_ continue_ rest ih =>
    subst returned
    have top := single_footprint fetched local_ rest.running_before_return missing
    have tail := ih running (fun p hp => by
      rw [local_eval base i s local_, instruction_preserves_permissions i local_ s p]
      exact missing p hp) rfl
    intro e member
    rcases List.mem_cons.mp member with h | h
    · exact top e (List.mem_singleton.mpr h)
    · exact tail e h
  | @ret s i live fetched local_ returned =>
    exact single_footprint fetched local_ running missing


def DirectionalFootprint (fetch reads writes : BitVec 64 → Prop) (events : List Event) : Prop :=
  ∀ e ∈ events,
    (∀ j < 4, fetch (e.observation.pc + BitVec.ofNat 64 j)) ∧
    (∀ a ∈ e.observation.accesses, a.WithinFootprint reads writes)

private theorem single_directional {base s i} {fetch reads writes : BitVec 64 → Prop}
    (fetched : (program base).fetchMem s.mem s.pc = some i)
    (local_ : localInstruction i = true)
    (after : ((program base).evalInst i s).status = .Running)
    (fetchBound : ∀ p, (s.mem.perm p).x = true → fetch p)
    (readBound : ∀ p, (s.mem.perm p).r = true → reads p)
    (writeBound : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = true → writes p) :
    DirectionalFootprint fetch reads writes [observe base s i] := by
  intro e member
  have same := List.mem_singleton.mp member
  subst e
  · constructor
    · intro j hj
      change fetch (s.pc + BitVec.ofNat 64 j)
      have ok : s.mem.canExec s.pc 4 = true := by
        unfold Arm64.Program.fetchMem at fetched
        repeat' split at fetched
        all_goals first | contradiction | simp_all
      have guard : s.mem.allPerm (·.x) s.pc 4 = true := ok
      have check := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) s.pc 4).mp guard j hj
      exact fetchBound _ check
    · intro access belongs j hj
      have allowed := instruction_accesses_allowed i local_ s (by simpa only [local_eval base i s local_] using after) access belongs
      exact Crypto.ARM64.Imported.allowed_within_footprint reads writes s.mem.perm s.mem
        (fun _ => rfl) readBound writeBound access allowed j hj

theorem ObservedSteps.directional_of_permissions {base s out events} {fetch reads writes : BitVec 64 → Prop}
    (ran : ObservedSteps base s out events true) (running : out.status = .Running)
    (fetchBound : ∀ p, (s.mem.perm p).x = true → fetch p)
    (readBound : ∀ p, (s.mem.perm p).r = true → reads p)
    (writeBound : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = true → writes p) : DirectionalFootprint fetch reads writes events := by
  generalize h : true = returned at ran
  induction ran with
  | done => contradiction
  | @step s out i trace returned live fetched local_ continue_ rest ih =>
    subst returned
    have top := single_directional fetched local_ rest.running_before_return fetchBound readBound writeBound
    have eq (p : BitVec 64) : ((program base).evalInst i s).mem.perm p = s.mem.perm p := by
      rw [local_eval base i s local_, instruction_preserves_permissions i local_ s p]
    have tail := ih running (fun p grant => fetchBound p (by rw [eq p] at grant; exact grant))
      (fun p grant => readBound p (by rw [eq p] at grant; exact grant))
      (fun p grant => writeBound p (by rw [eq p] at grant; exact grant)) rfl
    intro e member
    rcases List.mem_cons.mp member with h | h
    · exact top e (List.mem_singleton.mpr h)
    · exact tail e h
  | @ret s i live fetched local_ returned =>
    exact single_directional fetched local_ running fetchBound readBound writeBound

end Crypto.ARM64.SHA
