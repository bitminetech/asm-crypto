import Proofs.BlsAggregate.X86Exit
import Proofs.BlsAggregate.X86Launch

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)

theorem empty_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 426#64)
    (live : s.ms = none) (target : canonical (s.rip + 12#64) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a) :
    LinkedReplay (mainFamily base) a s (parentTrace emptyList s) (execute emptyList s) := by
  obtain ⟨_,_,_,l,_⟩ := empty_effect s live target
  exact fragment_replay (ops := emptyList) (off := 426) (by decide +kernel) pc code auth
    (by rw [empty_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) l

theorem invalid_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 433#64)
    (live : s.ms = none)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a) :
    LinkedReplay (mainFamily base) a s (parentTrace invalidSignature s) (execute invalidSignature s) := by
  obtain ⟨_,_,_,l,_⟩ := invalid_effect s live
  exact fragment_replay (ops := invalidSignature) (off := 433) (by decide +kernel) pc code auth
    (by rw [invalid_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩) l

theorem success_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 419#64)
    (live : s.ms = none) (target : canonical (s.rip + 19#64) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a) :
    LinkedReplay (mainFamily base) a s (parentTrace success s) (execute success s) := by
  obtain ⟨_,_,_,l,_⟩ := success_effect s live target
  exact fragment_replay (ops := success) (off := 419) (by decide +kernel) pc code auth
    (by rw [success_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) l

#print axioms empty_path
#print axioms invalid_path
#print axioms success_path

end Crypto.BlsAggregate.X86_64
