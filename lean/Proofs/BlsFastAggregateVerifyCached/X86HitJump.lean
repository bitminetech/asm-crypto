import Proofs.BlsFastAggregateVerifyCached.X86Report

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)
def skipToAdd : Instr := ⟨.jmp (.rel 320),5⟩

theorem skip_checked (fast : Bool) : checkFragment fast 536 [skipToAdd] = true := by
  cases fast <;> decide +kernel

theorem skip_replay {fast : Bool} {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 536#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (target : canonical (base+861#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s [(base+536#64,skipToAdd,[])]
      {s with rip := base+861#64} := by
  have data : DataGrants auth [skipToAdd] s := ⟨⟨[],rfl,by simp⟩,trivial⟩
  have dest : s.rip + 5#64 + 320#64 = base + 861#64 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have ok : execute [skipToAdd] s = {s with rip := base + 861#64} := by
    simp only [execute,List.foldl_cons,List.foldl_nil,skipToAdd]
    rw [step_jmp_rel _ (by exact live) (by
      change canonical (s.rip + 5#64 + 320#64) = true
      rwa [dest])]
    exact congrArg (fun addr => {s with rip := addr}) dest
  obtain ⟨ev,run⟩ := wrapper_replay_image (skip_checked fast) pc image code data
    (by rw [ok]; exact live)
  have trace : ev = [(s.rip,skipToAdd,[])] := by rw [replay_observes run];rfl
  rw [ok,trace,pc] at run
  exact profile_wrapper_linked run

#print axioms skip_checked
#print axioms skip_replay

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
