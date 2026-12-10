import Proofs.BlsG1Mul.X86ADXChildCalls

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.X86_64.Linked (LinkedReplay)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem double_args_replay {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 196#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth) :
    LinkedReplay (family base) auth s (parentTrace doubleArgs s) (execute doubleArgs s) ∧
      DoubleArgs s (execute doubleArgs s) := by
  have effect := double_args_effect s live
  refine ⟨fragment_replay checked_blocks.2.1 pc code authority ?_ effect.live,effect⟩
  rw [argument_images.1]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem add_args_replay {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 458#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth) :
    LinkedReplay (family base) auth s (parentTrace addArgs s) (execute addArgs s) ∧
      AddArgs s (execute addArgs s) := by
  have effect := add_args_effect s live
  refine ⟨fragment_replay checked_blocks.2.2.2.2.1 pc code authority ?_ effect.live,effect⟩
  rw [argument_images.2]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

#print axioms double_args_replay
#print axioms add_args_replay
end Crypto.BlsG1Mul.Standard.X86_64.ADX
