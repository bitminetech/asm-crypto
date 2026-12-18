import Proofs.BlsAggregate.X86RotationTrace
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

theorem gate_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 370#64)
    (live : s.ms = none) (target : canonical (s.rip + 63#64) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a) :
    LinkedReplay (mainFamily base) a s (parentTrace gate s) (execute gate s) := by
  exact fragment_replay (ops := gate) (off := 370) (by decide +kernel) pc code auth
    (by rw [gate_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩)
    (branch s live target).live

theorem rotation_path (base : Val) (s : Cpu) (a : Authority) (pc : s.rip = base + 394#64)
    (live : s.ms = none) (target : canonical (base + 354#64) = true)
    (code : loaded instructions base s) (auth : CodeAuthority instructions base a) :
    LinkedReplay (mainFamily base) a s (rotationTrace s) (rotate s) := by
  obtain ⟨_,_,_,_,_,_,_,l,p⟩ := exchange_effect s live
  have first : LinkedReplay (mainFamily base) a s (parentTrace exchange s) (execute exchange s) := by
    rw [exchange_events,exchange_bytes]
    exact exchange_replay s pc live code auth
  have canon : canonical ((execute exchange s).rip + (-43#64)) = true := by
    rw [p,pc,BitVec.add_assoc,BitVec.add_assoc];exact target
  obtain ⟨_,_,_,_,_,_,_,k,_⟩ := iterate_effect (execute exchange s) l canon
  exact first.append (fragment_replay (ops := iterate) (off := 397) (by decide +kernel)
    (by rw [p,pc,BitVec.add_assoc];rfl) (first.keeps_code ⟨auth.code,auth.separate⟩ code) auth
    (by rw [iterate_bytes];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) k)

#print axioms gate_path
#print axioms rotation_path

end Crypto.BlsAggregate.X86_64
