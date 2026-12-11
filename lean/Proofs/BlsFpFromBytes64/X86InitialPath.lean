import Proofs.BlsFpFromBytes64.X86ZeroPath

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrFromDigest.X86_64 (DataGrants observe observe_append)
open Crypto.ChaCha20.X86_64 (execute)

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem initialized_path {base : Val} (c : Invocation profile base) :
    ∃ events, LinkedReplay (family profile base) c.authority c.cpu events (initialized c.cpu) ∧
      observe (capture ++ loadInput) c.cpu = some events := by
  obtain ⟨head, first, firstTrace⟩ := capture_path c
  let s := captured c.cpu
  have src : s.regs.get .rdi = (input c.cpu).base := captured_source c.cpu
  have sp : s.regs.get .rsp = (localArea c.cpu).base := by rw [captured_stack, local_area_base]
  have live : s.ms = none := c.live
  have grants : DataGrants c.authority loadInput s := by
    have operands : execute ((List.range 8).flatMap loadLimb) s = operandsAfter s 8 :=
      staged_limbs_effect s _ live
    rw [loadInput, grants_append, operands]
    refine ⟨load_grants c s 8 (by decide) live src sp, ?_⟩
    exact clear_grants c _ ((operands_live s 8).trans live) ((operands_stack s 8).trans sp)
  have fetched := c.codeAuthority .wrapper
  have loaded := first.keeps_code ⟨fetched.code, fetched.separate⟩ (c.loaded .wrapper)
  have pc : s.rip = base + BitVec.ofNat 64 20 := by rw [captured_pc, c.pc]
  have done : (execute loadInput s).ms = none := (initialized_facts c).live.trans c.live
  obtain ⟨tail, last⟩ := wrapper_replay operands_checked pc loaded fetched grants done
  refine ⟨head ++ tail, first.append (wrapper_family (p := profile) last), ?_⟩
  rw [observe_append, firstTrace, capture_effect _ c.live, replay_observes last]
  rfl

end Crypto.BlsFpFromBytes64.X86_64
