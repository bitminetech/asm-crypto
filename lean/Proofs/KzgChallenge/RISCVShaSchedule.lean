import Proofs.RISCV64.SailScheduledCall

namespace Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (canExec_cells_eq)

set_option maxRecDepth 65536

private theorem data_kind {a : Access} {op : Op} {s : CPU} (inData : a ∈ op.accesses s) :
    a.isData = true := by
  cases a with
  | read | write => rfl
  | fetch addr n => cases op <;> simp [Op.accesses] at inData

theorem run_scheduled_sha {base : Addr} {s out : CPU} {code : List Instruction}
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
      StateAgrees final result ∧ BorrowAgreement P out result ∧ SystemRegistersAgree m final := by
  induction path generalizing tick t m with
  | nil => simp at hasReturn
  | @cons s out i tail decoded last rest ih =>
    cases perms with
    | cons loaded allowed later =>
      let current := t.write (env.advance tick t)
      let resumed := resumeRAM m current.mem
      have before : BorrowAgreement P s current := agree.trans ⟨rfl,rfl,env.preserves tick t⟩
      have mview : StateAgrees resumed current := resumeRAM_registers m t _ view.regs
      have sysBefore : SystemRegistersAgree m resumed := fun _ _ => rfl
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
        refine ⟨next,i.step current,?_,nextView,after,sysBefore.trans sys⟩
        dsimp only [current] at obs cost
        have eta : (⟨.ret,i.bytes⟩ : Instruction) = i := by rw [← returning]
        simp [returning, accessTrace, TimingProfile.runCost, eta, ← obs, cost, current]
      · have tailRet : ∃ j ∈ tail, j.op = .ret := by
          obtain ⟨j,member,ret⟩ := hasReturn
          rcases List.mem_cons.mp member with eq | later
          · subst j; exact (returning ret).elim
          · exact ⟨j,later,ret⟩
        obtain ⟨final,result,tailRun,finalView,lastAgree,sysAfter⟩ := ih later tailRet
          ((permitted_step_exec i s _ _).trans executable)
          (fun a h => placed a (List.mem_append_right _ h)) (site.2 _ (step_offset returning))
          (fun a h => footprint a (List.mem_append_right _ h)) (tick+1) (i.step current)
          after (mboard.of_system sys) nextView
        refine ⟨final,result,?_,finalView,lastAgree,sysBefore.trans (sys.trans sysAfter)⟩
        dsimp only [current] at obs cost tailRun
        simp [returning, tailRun, accessTrace, TimingProfile.runCost, ← obs, cost]

end Crypto.RISCV64.SailPort
