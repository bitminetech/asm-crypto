import Proofs.AES128CTR.X86RipAccess
import Proofs.AES128CTR.X86PublicFragment

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)

theorem direct_call_data (a : Authority) (s : Cpu) (args : List Instr) (delta : Val)
    (live : (execute args s).ms = none)
    (checked : args.all (fun i => operationChecked i && linear i) = true)
    (pure : ripOperands args 0 = some [])
    (stack : (execute args s).regs.get .rsp = s.regs.get .rsp)
    (grant : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩) :
    DataGrants a (args ++ [⟨.call (.rel delta), 5⟩]) s := by
  have before : DataGrants a args s :=
    DataGrants.of_rip s.rip s args 0 (by simp) live checked [] pure (by simp)
  apply (data_grants_append _ _ _ _).mpr
  refine ⟨before, ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], ?_, ?_⟩, True.intro⟩⟩
  · simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, stack]
  · intro event seen
    obtain rfl := List.mem_singleton.mp seen
    exact grant

theorem direct_call_public {s t : Cpu} {args : List Instr} (delta : Val)
    (pc : s.rip = t.rip) (checked : checkPublicFragment [] args = true)
    (liveS : (execute args s).ms = none) (liveT : (execute args t).ms = none)
    (stack : (execute args s).regs.get .rsp = (execute args t).regs.get .rsp) :
    observations (args ++ [⟨.call (.rel delta), 5⟩]) s = observations (args ++ [⟨.call (.rel delta), 5⟩]) t := by
  obtain ⟨front, state⟩ := public_fragment (known := []) ⟨pc, by simp⟩ checked liveS liveT
  rw [observations_append, observations_append, front]
  simp [observations, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, state.pc, stack]

end Crypto.AES128CTR.X86_64
