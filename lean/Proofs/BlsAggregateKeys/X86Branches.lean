import Proofs.BlsAggregateKeys.X86LaunchTrace
import Proofs.BlsAggregateKeys.X86Iterate
import Proofs.BlsAggregateKeys.X86Empty

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {base : Val} {s : Cpu} {a : Authority}

theorem gate_path (pc : s.rip = base+223#64) (code : loaded instructions base s)
    (auth : CodeAuthority instructions base a) (live : s.ms = none) (target : canonical (s.rip+328#64) = true) :
    LinkedReplay (mainFamily base) a s (parentTrace gate s) (execute gate s) :=
  fragment_replay fragments.2.2.2.2.1 pc code auth
    (by rw [gate_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) (branch s live target).live

theorem iterate_path (pc : s.rip = base+281#64) (code : loaded instructions base s)
    (auth : CodeAuthority instructions base a) (live : s.ms = none) (target : canonical (s.rip+(-74#64)) = true) :
    LinkedReplay (mainFamily base) a s (parentTrace iterate s) (execute iterate s) :=
  fragment_replay fragments.2.2.2.2.2.2.2.2.1 pc code auth
    (by rw [iterate_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩)
    (iterate_effect s live target).2.2.2.2.2.1

theorem empty_path (pc : s.rip = base+569#64) (code : loaded instructions base s)
    (auth : CodeAuthority instructions base a) (live : s.ms = none) (target : canonical (s.rip-18#64) = true) :
    LinkedReplay (mainFamily base) a s (parentTrace emptyList s) (execute emptyList s) :=
  fragment_replay fragments.2.2.2.2.2.2.2.2.2.2.2 pc code auth (empty_grants a s)
    (empty_effect s live target).2.2.2.1

end Crypto.BlsAggregateKeys.X86_64
