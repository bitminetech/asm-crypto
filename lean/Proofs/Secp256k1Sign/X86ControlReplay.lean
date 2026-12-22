import Proofs.Secp256k1Sign.X86ControlCode

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxRecDepth 23000
set_option maxHeartbeats 3300000
attribute [local irreducible] runOps parentTrace

open ECDH.X86_64 (DataGrants)

private theorem seedControl_data (a : Authority) (s : Cpu) : DataGrants a seedControl s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem seedControl_replay {os base s a} (pc : s.rip = base + 0x399#64)
    (code : BoundCode os base a s) (live : s.ms = none) :
    LinkedReplay (family os base) a s (parentTrace seedControl s) (runOps seedControl s) := by
  apply fragment_replay (seedControl_checked os) pc code.loaded code.rights (seedControl_data a s)
  exact (header_effect s true live (by simp)).frame.live

private theorem countControl_data (a : Authority) (s : Cpu) : DataGrants a countControl s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem countControl_replay {os base s a} (pc : s.rip = base + 0x467#64)
    (code : BoundCode os base a s) (live : s.ms = none)
    (n : Fin 17) (c : s.regs.get .r13 = BitVec.ofNat 64 (n.val+1)) (target : canonical (s.rip + 0x34f#64) = true) :
    LinkedReplay (family os base) a s (parentTrace countControl s) (runOps countControl s) := by
  apply fragment_replay (countControl_checked os) pc code.loaded code.rights (countControl_data a s)
  exact (count_effect s n c live target).frame.live

private theorem retryControl_data (a : Authority) (s : Cpu) : DataGrants a retryControl s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem retryControl_replay {os base s a} (pc : s.rip = base + 0x7aa#64)
    (code : BoundCode os base a s) (live : s.ms = none)
    (target : canonical (s.rip - 0x3ff#64) = true) :
    LinkedReplay (family os base) a s (parentTrace retryControl s) (runOps retryControl s) := by
  apply fragment_replay (retryControl_checked os) pc code.loaded code.rights (retryControl_data a s)
  exact (header_effect s false live (fun _ => target)).frame.live

end Crypto.Secp256k1.Sign.X86_64
