import Proofs.BlsG2Mul.X86StandardBoundaryFrame

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000

theorem capture_checked :
    checkFragment 0 capture = true := by decide +kernel

theorem capture_replay {base : Val} {a : Authority} (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (Crypto.BlsG2Mul.Standard.X86_64.parentTrace capture s) (execute capture s) := by
  exact fragment_replay capture_checked (by simpa using pc) code rights
    (capture_grants s a live valid write) (capture_effect s live).live

theorem seed_checked : checkFragment 326 seedCounter = true := by decide +kernel
theorem restore_checked : checkFragment 1085 restoreCaller = true := by decide +kernel

theorem seed_replay {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base+326#64)
    (live : s.ms = none) (code : loaded instructions base s) (rights : CodeAuthority instructions base a) :
    LinkedReplay (family base) a s (Crypto.BlsG2Mul.Standard.X86_64.parentTrace seedCounter s) (execute seedCounter s) := by
  have running : (execute seedCounter s).ms = none := by rw [seed_counter_state s live]; exact live
  exact fragment_replay seed_checked pc code rights ⟨⟨[],rfl,by simp⟩,trivial⟩ running

theorem restore_replay {base : Val} {a : Authority} (initial s : Cpu)
    (pc : s.rip = base+1085#64) (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (ready : ReturnReady initial s)
    (read : ∀ i < 56, canonical (s.regs.get .rsp+584#64+BitVec.ofNat 64 i) = true ∧
      a.readable (s.regs.get .rsp+584#64+BitVec.ofNat 64 i)) :
    LinkedReplay (family base) a s (Crypto.BlsG2Mul.Standard.X86_64.parentTrace restoreCaller s) (execute restoreCaller s) ∧
      Returned initial s (execute restoreCaller s) := by
  have facts := restore_effect initial s ready
  refine ⟨?_,facts⟩
  exact fragment_replay restore_checked pc code rights (restore_data s a ready.live read) facts.live

#print axioms restore_replay
end Crypto.BlsG2Mul.Standard.X86_64
