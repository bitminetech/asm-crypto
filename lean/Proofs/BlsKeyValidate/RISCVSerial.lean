import Proofs.BlsKeyValidate.RISCVExit
import Proofs.BlsKeyValidate.RISCVSchedule

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.BlsKeyValidatePoint.RISCV64 (Path native_agree_reg restrictSchedule)
open Crypto.BlsG1Uncompress.RISCV64 (SamePublic)
open Crypto.AES128CTR.RISCV64 (observations observations_length runDecoded)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def instructionBound : Nat := BlsKeyValidatePoint.RISCV64.instructionBound + 36

theorem child_saved {base : Addr} {s t u : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)}
    (r : Resources base s) (entry : Arrival base s t) (before : Saved s t)
    (path : Path (scopeAt base s) env tick m t events n u)
    (owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t)
      (Crypto.RISCV64.memoryEvent a)) : Saved s u := by
  intro p hit
  have held : (scopeAt base s).protected p := .inr (.inl (saved_inside r hit))
  exact (path.run.frame p held (fun e he a ha write =>
    saved_disjoint r entry p hit ((owned e he a ha).2.1 p write))).trans (before p hit)

theorem retire_pair {base : Addr} {s t : CPU}
    {envS : MemorySchedule (scopeAt base s).protected} {envT : MemorySchedule (scopeAt base t).protected}
    {m n : Machine} (pcS : s.pc = base) (pcT : t.pc = base)
    (rS : Resources base s) (rT : Resources base t) (same : SamePublic s t)
    (boardS : ScalarBoard m) (boardT : ScalarBoard n) (stateS : StateAgrees m s) (stateT : StateAgrees n t) :
    ∃ events mOut nOut u v, events.length ≤ instructionBound ∧
      Path (scopeAt base s) envS 0 m s events mOut u ∧
      Path (scopeAt base t) envT 0 n t events nOut v ∧ Result base s u ∧ Result base t v := by
  obtain ⟨m₀,u₀,launchS,agreeS⟩ := launched (env := envS) pcS rS boardS stateS
  obtain ⟨n₀,v₀,launchT,agreeT⟩ := launched (env := envT) pcT rT boardT stateT
  let first := observations launch s
  have trace := launch_public (pcS.trans pcT.symm) same.stack
  rw [← trace] at launchT
  have entryS := arrival pcS agreeS
  have entryT := arrival pcT agreeT
  have bytesS := child_input rS entryS (fun p h => launchS.frame p (.inl h) (fun w => rS.separated p w h))
  have bytesT := child_input rT entryT (fun p h => launchT.frame p (.inl h) (fun w => rT.separated p w h))
  have childSame : SamePublic u₀ v₀ := by
    refine ⟨?_, ?_, ?_, ?_, bytesS.trans (same.bytes.trans bytesT.symm)⟩
    · rw [entryS.stack, entryT.stack, same.stack]
    · rw [entryS.input, entryT.input, same.input]
    · rw [entryS.scratch, entryT.scratch, same.stack]
    · rw [entryS.link, entryT.link]
  have childS := admit rS entryS launchS
  have childT := admit rT entryT launchT
  obtain ⟨middle,m₁,n₁,u₁,v₁,bound,walkS,walkT,valueS,valueT⟩ :=
    BlsKeyValidatePoint.RISCV64.retire_pair
      (envS := restrictSchedule (shifted envS first.length) (child_protected rS entryS))
      (envT := restrictSchedule (shifted envT first.length) (child_protected rT entryT))
      entryS.pc entryT.pc childS childT childSame
      (boardS.of_system launchS.system) (boardT.of_system launchT.system) launchS.state launchT.state
  have midS : Path (scopeAt base s) envS (0 + first.length) m₀ u₀ middle m₁ u₁ := by
    simpa only [Nat.zero_add, Nat.add_zero] using
      (rejoin (outer := scopeAt base s) (fun p h => .inl (child_exclusive rS entryS p h)) walkS)
  have midT : Path (scopeAt base t) envT (0 + first.length) n₀ v₀ middle n₁ v₁ := by
    simpa only [Nat.zero_add, Nat.add_zero] using
      (rejoin (outer := scopeAt base t) (fun p h => .inl (child_exclusive rT entryT p h)) walkT)
  let prev := first ++ middle
  have preS : Path (scopeAt base s) envS 0 m s prev m₁ u₁ := launchS.append midS
  have preT : Path (scopeAt base t) envT 0 n t prev n₁ v₁ := launchT.append midT
  have saveS := child_saved rS entryS (saved_launch rS pcS agreeS) midS walkS.owned
  have saveT := child_saved rT entryT (saved_launch rT pcT agreeT) midT walkT.owned
  have pc₁S := valueS.pc.trans entryS.link
  have pc₁T := valueT.pc.trans entryT.link
  have sp₁S := valueS.stack.trans entryS.stack
  have sp₁T := valueT.stack.trans entryT.stack
  have dst₁S : u₁.reg 18#5 = s.reg 11#5 :=
    (valueS.saved ⟨3,18#5⟩ (by decide +kernel)).trans entryS.destination
  have dst₁T : v₁.reg 18#5 = t.reg 11#5 :=
    (valueT.saved ⟨3,18#5⟩ (by decide +kernel)).trans entryT.destination
  have noTarget (reg : Crypto.RISCV64.Reg)
      (h : ∀ op ∈ launch, Crypto.AES128CTR.RISCV64.Op.registerTarget op ≠ some reg) (a : CPU) :
      (runDecoded launch a).reg reg = a.reg reg :=
    Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ h
  have gpS := valueS.gp.trans ((native_agree_reg agreeS _).trans (noTarget 3#5 (by decide +kernel) s))
  have gpT := valueT.gp.trans ((native_agree_reg agreeT _).trans (noTarget 3#5 (by decide +kernel) t))
  have tpS := valueS.tp.trans ((native_agree_reg agreeS _).trans (noTarget 4#5 (by decide +kernel) s))
  have tpT := valueT.tp.trans ((native_agree_reg agreeT _).trans (noTarget 4#5 (by decide +kernel) t))
  obtain ⟨mOut,u,tailS,valS⟩ :=
    close rS preS pc₁S sp₁S dst₁S saveS gpS tpS (bytesS ▸ valueS.status) (boardS.of_system preS.system)
  obtain ⟨nOut,v,tailT,valT⟩ :=
    close rT preT pc₁T sp₁T dst₁T saveT gpT tpT (bytesT ▸ valueT.status) (boardT.of_system preT.system)
  have traceEnd : observations finish u₁ = observations finish v₁ :=
    finish_public (pc₁S.trans pc₁T.symm) (sp₁S.trans (by rw [same.stack, sp₁T]))
      (dst₁S.trans (same.output.trans dst₁T.symm))
  rw [← traceEnd] at tailT
  refine ⟨prev ++ observations finish u₁,mOut,nOut,u,v,?_,preS.append tailS,preT.append tailT,valS,valT⟩
  simp only [prev, first, List.length_append, observations_length, instructionBound]
  have len : launch.length + finish.length = 36 := by decide +kernel
  omega

def stationary (P : Addr → Prop) : MemorySchedule P :=
  ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩

theorem serial {base : Addr} {s : CPU} {m : Machine} (pc : s.pc = base)
    (r : Resources base s) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ events final out,
      BlsKeyValidatePoint.RISCV64.NativeRun (stationary (fun _ => True)) 0 m s events final out ∧
      StateAgrees final out ∧ Crypto.RISCV64.SailPort.SystemRegistersAgree m final ∧
      events.length ≤ instructionBound ∧ Result base s out ∧
      ∀ p, ¬(scopeAt base s).exclusive p → out.mem.cells p = s.mem.cells p := by
  let env := stationary (scopeAt base s).protected
  obtain ⟨events,final,_,out,_,bound,walk,_,value,_⟩ :=
    retire_pair (envS := env) (envT := env) pc pc r r ⟨rfl,rfl,rfl,rfl,rfl⟩ board board state state
  let incl : ∀ p, (scopeAt base s).protected p → True := fun _ _ => trivial
  have actual :
      BlsKeyValidatePoint.RISCV64.NativeRun
        (restrictSchedule (shifted (stationary (fun _ => True)) 0) incl) 0 m s events final out := walk.run
  have run := rejoin_run actual
  exact ⟨events,final,out,run,walk.state,walk.system,bound,value,
    fun p outside => run.frame p trivial (fun e he a ha hit => outside ((walk.owned e he a ha).2.1 p hit))⟩

#print axioms retire_pair
#print axioms serial

end Crypto.BlsKeyValidate.RISCV64
