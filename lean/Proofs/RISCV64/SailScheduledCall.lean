import Proofs.RISCV64.SailCall

namespace Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (canExec_cells_eq caller_region_contains_offset)

set_option maxRecDepth 65536

/-- A memory schedule resumes before each fetch. Both the public event list and
the cost are computed from the instruction actually returned by Sail's decoder. -/
noncomputable def runScheduled {P : Addr → Prop} (env : MemorySchedule P) (timing : TimingProfile) :
    Nat → Machine → CPU → Nat → Option (Machine × CPU × List Access × Nat)
  | _, _, _, 0 => none
  | tick, m, s, fuel+1 => do
    let current := s.write (env.advance tick s)
    let .ok (some ast) next := stepScalar.run (resumeRAM m current.mem) | none
    let op ← scalarOp ast
    let i : Instruction := ⟨op,fetchedBytes (instructionBits current.mem current.pc)⟩
    let after := i.step current
    let events := i.observations current
    let cost := timing.cost i current
    if op = .ret then return (next, after, events, cost)
    let (final, out, rest, more) ← runScheduled env timing (tick+1) next after fuel
    return (final, out, events ++ rest, cost + more)

private theorem data_kind {a : Access} {op : Op} {s : CPU} (inData : a ∈ op.accesses s) :
    a.isData = true := by
  cases a with
  | read | write => rfl
  | fetch addr n => cases op <;> simp [Op.accesses] at inData

theorem run_scheduled_image {base : Addr} {s out : CPU} {code : List Instruction}
    (path : ImageExecution base s code out) (perms : PermittedPath base s code)
    (hasReturn : ∃ i ∈ code, i.op = .ret)
    (imageInRAM : RAMWindow base image.size) (baseAligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (placed : ∀ a ∈ accessTrace code s, a.isData = true → DataPlacement a)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    {P : Addr → Prop} (env : MemorySchedule P) (timing : TimingProfile)
    (imageWithin : ∀ j < image.size, P (base + BitVec.ofNat 64 j))
    (footprint : ∀ a ∈ accessTrace code s, a.Within P)
    (tick : Nat) (t : CPU) (agree : BorrowAgreement P s t)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final result, runScheduled env timing tick m t code.length =
      some (final,result,accessTrace code s,timing.runCost code s) ∧
      StateAgrees final result ∧ SystemRegistersAgree m final ∧ BorrowAgreement P out result := by
  induction path generalizing tick t m with
  | nil => simp at hasReturn
  | @cons s out i tail decoded last rest ih =>
    cases perms with
    | cons loaded allowed later =>
      let current := t.write (env.advance tick t)
      let resumed := resumeRAM m current.mem
      have before : BorrowAgreement P s current := agree.trans ⟨rfl,rfl,env.preserves tick t⟩
      have mview : StateAgrees resumed current := resumeRAM_registers m t _ view.regs
      have mboard : ScalarBoard resumed := board.replaceRAM _
      have obs := before.observations i
      have loaded' := loaded.of_cells (fun j h => (before.memory _ (imageWithin j h)).symm)
      have decoded' : decodeAt (current.pc-base).toNat = some i := before.pc ▸ decoded
      have one (a : Access) (ha : a ∈ i.observations s) := footprint a (List.mem_append_left _ ha)
      have allowed' : (i.observations current).all (Access.permitted current.mem) = true := by
        rw [← obs]
        apply List.all_eq_true.mpr
        intro a h
        rw [← a.permitted_agrees s.mem current.mem P before.memory (one a h)]
        exact List.all_eq_true.mp allowed a h
      have fetchable : current.mem.canExec base (codeEnd + 2) = true := by
        rw [← canExec_cells_eq s.mem current.mem base _ (fun j hj => before.memory _ (imageWithin j
          (Nat.lt_of_lt_of_le hj (by decide +kernel : codeEnd+2 ≤ image.size))))]
        exact executable
      have data (a : Access) (ha : a ∈ i.op.accesses current) : DataPlacement a := by
        have hat : a ∈ i.observations current := List.mem_cons_of_mem _ ha
        rw [← obs] at hat
        exact placed a (List.mem_append_left _ hat) (data_kind ha)
      have site := sha_site boundary decoded
      have currentBoundary : (current.pc-base).toNat ∈ shaStarts := before.pc ▸ boundary
      have here := decoded_fetch_placement decoded' imageInRAM baseAligned fetchable
      obtain ⟨ast,next,step,projection,width,nextView,sys⟩ := imageStep mboard mview loaded' decoded'
        (sha_certificate resumed mboard.decode _ currentBoundary) site.1 here data allowed'
      have after := i.step_local before (fun a h => one a (List.mem_cons_of_mem _ h))
      have cost : timing.cost i current = timing.cost i s := by
        rw [timing.observationLaw i current, ← obs, ← after.pc, ← timing.observationLaw i s]
      change stepScalar.run (resumeRAM m (env.advance tick t)) = _ at step
      change fetchedBytes (instructionBits (env.advance tick t) t.pc) = _ at width
      simp only [List.length_cons, runScheduled, step, projection,
        memory_write, pc_write, width]
      by_cases returning : i.op = .ret
      · obtain rfl := last returning
        cases rest
        refine ⟨next,i.step current,?_,nextView,sys,after⟩
        dsimp only [current] at obs cost
        have eta : (⟨.ret,i.bytes⟩ : Instruction) = i := by rw [← returning]
        simp [returning, accessTrace, TimingProfile.runCost, eta, ← obs, cost, current]
      · have tailRet : ∃ j ∈ tail, j.op = .ret := by
          obtain ⟨j,member,ret⟩ := hasReturn
          rcases List.mem_cons.mp member with eq | later
          · subst j; exact (returning ret).elim
          · exact ⟨j,later,ret⟩
        obtain ⟨final,result,tailRun,finalView,lastSys,lastAgree⟩ := ih later tailRet
          ((permitted_step_exec i s _ _).trans executable)
          (fun a h => placed a (List.mem_append_right _ h)) (site.2 _ (step_offset returning))
          (fun a h => footprint a (List.mem_append_right _ h)) (tick+1) (i.step current)
          after (mboard.of_system sys) nextView
        refine ⟨final,result,?_,finalView,sys.trans lastSys,lastAgree⟩
        dsimp only [current] at obs cost tailRun
        simp [returning, tailRun, accessTrace, TimingProfile.runCost, ← obs, cost]

theorem sha256_sail_scheduled_full {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent) (place : CallerPlacement base s extent)
    (env : BorrowedEnvironment base s extent) (timing : TimingProfile)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final out, runScheduled env.schedule timing 0 m s (callSteps message.bytes.size) =
      some (final,out,accessTrace (callCode message.bytes.size) s,timing.runCost (callCode message.bytes.size) s) ∧
      StateAgrees final out ∧ SystemRegistersAgree m final ∧ CallResult s out message ∧
      ∀ a ∈ accessTrace (callCode message.bytes.size) s,
        Crypto.Baseline.CallAccess (callBorrow base s extent) (memoryEvent a) ∧
        ∀ tick st, ¬ Crypto.Baseline.DataRace (memoryEvent a) (env.events tick st) := by
  obtain ⟨serial,path,perms,answer,_⟩ := sha_call_path entry
  have boundary : (s.pc-base).toNat ∈ shaStarts := by simpa [entry.pc] using sha_entry_boundary
  have imageWithin (j : Nat) (hj : j < image.size) : (callBorrow base s extent).protected
      (base + BitVec.ofNat 64 j) := .inl (.inr (caller_region_contains_offset (callerImage base) entry.imageValid j hj))
  obtain ⟨final,out,ran,agree,system,borrow⟩ := run_scheduled_image path perms (call_has_return _)
    place.imageWindow entry.imageAligned place.fetchExecutable (place.access_trace entry) boundary
    env.schedule timing imageWithin (call_access_borrow entry path) 0 s (.refl _ _) board view
  have budget : (callCode message.bytes.size).length = callSteps message.bytes.size := call_instruction_count _
  rw [budget] at ran
  exact ⟨final,out,ran,agree,system,CallResult.of_borrow_agreement entry answer borrow,fun a h =>
    ⟨borrowed_access_safe entry path a h,fun tick st => borrowed_access_no_race entry path a h _ (env.allowed tick st)⟩⟩

theorem sha256_sail_scheduled {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent) (place : CallerPlacement base s extent)
    (env : BorrowedEnvironment base s extent) (timing : TimingProfile)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final out, runScheduled env.schedule timing 0 m s (callSteps message.bytes.size) =
      some (final,out,accessTrace (callCode message.bytes.size) s,timing.runCost (callCode message.bytes.size) s) ∧
      StateAgrees final out ∧ CallResult s out message ∧
      ∀ a ∈ accessTrace (callCode message.bytes.size) s,
        Crypto.Baseline.CallAccess (callBorrow base s extent) (memoryEvent a) ∧
        ∀ tick st, ¬ Crypto.Baseline.DataRace (memoryEvent a) (env.events tick st) := by
  obtain ⟨final, out, ran, agree, _, result, effects⟩ :=
    sha256_sail_scheduled_full entry place env timing board view
  exact ⟨final, out, ran, agree, result, effects⟩

end Crypto.RISCV64.SailPort
