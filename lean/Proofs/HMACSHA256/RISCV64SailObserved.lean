import Proofs.HMACSHA256.RISCV64SailResolver

namespace Crypto.HMACSHA256.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D (instruction)

/-- Each external resume is followed by a Sail instruction. The decoded operands
and width determine its architectural observation and symbolic successor. The
two projections correspond to the linked routines and the nested SHA helper. -/
inductive LinkedSailRun (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : LinkedSailRun base env tick m s [] m s
  | localStep {tick : Nat} {m next final : Machine} {s out : CPU} {r : Routine}
      {op : Op} {ast : instruction} {events : List (List Access)}
      (body : r ∈ localBodies)
      (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc
        (env.advance tick s).read8 = some op)
      (decode : let cur := s.write (env.advance tick s); let x := resumeRAM m cur.mem
        decodeFetched x (instructionBits cur.mem cur.pc) = some (op.width,.ok ast x))
      (projection : hmacInstruction (op.width,ast) = some op)
      (executed : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (view : StateAgrees next (op.step (s.write (env.advance tick s))))
      (tail : LinkedSailRun base env (tick+1) next (op.step (s.write (env.advance tick s))) events final out) :
      LinkedSailRun base env tick m s (op.accesses (s.write (env.advance tick s)) :: events) final out
  | sha {tick : Nat} {m next final : Machine} {s out : CPU} {i : Instruction}
      {ast : instruction} {events : List (List Access)}
      (fetched : fetched (shaAddress base) (s.write (env.advance tick s)) = some i)
      (width : fetchedBytes (instructionBits (env.advance tick s) s.pc) = i.bytes)
      (projection : scalarOp ast = some i.op)
      (executed : stepScalar.run (resumeRAM m (env.advance tick s)) = .ok (some ast) next)
      (view : StateAgrees next (i.step (s.write (env.advance tick s))))
      (tail : LinkedSailRun base env (tick+1) next (i.step (s.write (env.advance tick s))) events final out) :
      LinkedSailRun base env tick m s (i.observations (s.write (env.advance tick s)) :: events) final out

private theorem localObserved {base : Addr} {config m : Machine} {r : Routine} {s : CPU} {op : Op}
    (place : LocalSailStep base config r s op) (board : ScalarBoard config)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (same : SystemRegistersAgree config m) (view : StateAgrees m s) :
    ∃ ast next, decodeFetched m (instructionBits s.mem s.pc) = some (op.width,.ok ast m) ∧
      hmacInstruction (op.width,ast) = some op ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  obtain ⟨n,ast,rfl,minimum,certificate,projection,shared⟩ := place.decode m same
  have b := board.of_system same
  have decode := hmac_decode_from_linked_memory r base m s op ast _ fetched rfl minimum certificate
  have retired := hmac_retiresTo_at_placement m s view b place.fetch.1 _ ast op projection rfl
    place.jumpAligned shared
  have ready := hmac_scheduled_step_of_image r base m s op ast _ fetched rfl minimum certificate
    b.bare (halfwordAddress _ place.fetch.1) b.compressed (b.exactFetchGrants place.fetch) retired
  obtain ⟨next,run,after,system⟩ := ready.run view
  exact ⟨ast,next,decode,projection,run,after,system⟩

private theorem shaObserved {base : Addr} {config m : Machine} {s after : CPU} {ev : List Access}
    {returned : Bool} (checked : checkedStep base s = some (after,ev,returned))
    (place : SHASailStep base config s) (board : ScalarBoard config)
    (same : SystemRegistersAgree config m) (view : StateAgrees m s) :
    ∃ i ast next, fetched base s = some i ∧ i.step s = after ∧ i.observations s = ev ∧
      fetchedBytes (instructionBits s.mem s.pc) = i.bytes ∧ scalarOp ast = some i.op ∧
      stepScalar.run m = .ok (some ast) next ∧ StateAgrees next after ∧ SystemRegistersAgree m next := by
  cases parsed : fetched base s with
  | none => simp [checkedStep,parsed] at checked
  | some i =>
    by_cases rights : (i.observations s).all (Access.permitted s.mem) = true
    · simp only [checkedStep,parsed,rights,if_true,Option.some.injEq,Prod.mk.injEq] at checked
      obtain ⟨rfl,rfl,_⟩ := checked
      obtain ⟨ok,ram⟩ := place.placement i parsed
      have decode := (fetch_loaded base s place.loaded).symm.trans parsed
      obtain ⟨ast,next,ran,projection,width,after,system⟩ :=
        imageStep (board.of_system same) view place.loaded decode (place.decode m same) ok place.fetch ram rights
      exact ⟨i,ast,next,rfl,rfl,rfl,width,projection,ran,after,system⟩
    · simp [checkedStep,parsed,rights] at checked

theorem PlacedSchedule.observed {base : Addr} {config : Machine} {P : Addr → Prop}
    {env : MemorySchedule P} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : PlacedSchedule base config env tick s events out) (board : ScalarBoard config)
    {m : Machine} (same : SystemRegistersAgree config m) (view : StateAgrees m s) :
    ∃ final, LinkedSailRun base env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil tick s => exact ⟨m,.nil tick m s,view,fun _ _ => rfl⟩
  | @localStep tick s out r op events body fetched allowed place tail ih =>
    let resumed := resumeRAM m (env.advance tick s)
    have stable : SystemRegistersAgree m resumed := fun _ _ => rfl
    have cur := resumeRAM_registers m s (env.advance tick s) view.regs
    obtain ⟨ast,next,decode,projection,ran,after,system⟩ := localObserved place board fetched (same.trans stable) cur
    obtain ⟨final,rest,result,preserved⟩ := ih ((same.trans stable).trans system) after
    exact ⟨final,.localStep body fetched decode projection ran after rest,result,stable.trans (system.trans preserved)⟩
  | @sha tick s next out ev events returned checked place tail ih =>
    let resumed := resumeRAM m (env.advance tick s)
    have stable : SystemRegistersAgree m resumed := fun _ _ => rfl
    have cur := resumeRAM_registers m s (env.advance tick s) view.regs
    obtain ⟨i,ast,actual,fetched,rfl,rfl,width,projection,ran,after,system⟩ :=
      shaObserved checked place board (same.trans stable) cur
    obtain ⟨final,rest,result,preserved⟩ := ih ((same.trans stable).trans system) after
    exact ⟨final,.sha fetched width projection ran after rest,result,stable.trans (system.trans preserved)⟩

end Crypto.HMACSHA256.RISCV64
