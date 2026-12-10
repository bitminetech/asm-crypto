import Proofs.BlsG1Mul.X86BoundaryFrame

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 13000000

theorem trace_profile_agreement (ops : List Instr) (s : Cpu) :
    ADX.parentTrace ops s = parentTrace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [ADX.parentTrace,parentTrace,ih]

theorem parent_trace_length (ops : List Instr) (s : Cpu) :
    (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace,List.length_cons,ih]

theorem capture_checked :
    checkFragment 0 capture = true ∧ ADX.checkFragment 0 capture = true := by decide +kernel

theorem capture_replay {base : Val} {a : Authority} (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace capture s) (execute capture s) := by
  exact fragment_replay capture_checked.1 (by simpa using pc) code rights
    (capture_grants s a live valid write) (capture_effect s live).live

theorem infinity_replay {base : Val} {a : Authority} (s : Cpu) (site : InfinitySite)
    (pc : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site false)) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    {dst : Val} (destination : dst = s.regs.get .rsp+boundaryDestination site)
    (lo : (pointRegion dst).Valid) (hi : (pointRegion (dst+48#64)).Valid)
    (loAway : (pointRegion dst).Disjoint ⟨oneLiteral base,48⟩)
    (hiAway : (pointRegion (dst+48#64)).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord a (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat))))
    (write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8*(i.val : Nat)))) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode site) s)
      (execute (boundaryInfinityCode site) s) ∧
      BoundaryInfinityFacts base site s (execute (boundaryInfinityCode site) s) := by
  obtain ⟨grants,facts⟩ := boundary_infinity_data base s a site pc live pool destination lo hi loAway hiAway read write
  refine ⟨?_,facts⟩
  exact fragment_replay (boundary_infinity_checked site).1 pc code rights grants facts.live

theorem seed_replay {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base+190#64)
    (live : s.ms = none) (code : loaded instructions base s) (rights : CodeAuthority instructions base a) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter s) (execute seedCounter s) := by
  have running : (execute seedCounter s).ms = none := by rw [seed_counter_state s live]; exact live
  exact fragment_replay boundary_checked.2.2.2.2.2.1 pc code rights ⟨⟨[],rfl,by simp⟩,trivial⟩ running

theorem restore_replay {base : Val} {a : Authority} (initial s : Cpu)
    (pc : s.rip = base+687#64) (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (ready : ReturnReady initial s)
    (read : ∀ i < 56, canonical (s.regs.get .rsp+440#64+BitVec.ofNat 64 i) = true ∧
      a.readable (s.regs.get .rsp+440#64+BitVec.ofNat 64 i)) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace restoreCaller s) (execute restoreCaller s) ∧
      Returned initial s (execute restoreCaller s) := by
  have facts := restore_effect initial s ready
  refine ⟨?_,facts⟩
  exact fragment_replay boundary_checked.2.2.2.2.2.2.2.2.2.2 pc code rights (restore_data s a ready.live read) facts.live

namespace ADX

theorem capture_replay {base : Val} {a : Authority} (s : Cpu)
    (pc : s.rip = base) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace capture s) (execute capture s) := by
  rw [← trace_profile_agreement]
  exact fragment_replay capture_checked.2 (by simpa using pc) code rights
    (capture_grants s a live valid write) (capture_effect s live).live

theorem infinity_replay {base : Val} {a : Authority} (s : Cpu) (site : InfinitySite)
    (pc : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site false)) (live : s.ms = none)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    {dst : Val} (destination : dst = s.regs.get .rsp+boundaryDestination site)
    (lo : (pointRegion dst).Valid) (hi : (pointRegion (dst+48#64)).Valid)
    (loAway : (pointRegion dst).Disjoint ⟨oneLiteral base,48⟩)
    (hiAway : (pointRegion (dst+48#64)).Disjoint ⟨oneLiteral base,48⟩)
    (read : ∀ i : Fin 6, ReadWord a (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat))))
    (write : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8*(i.val : Nat)))) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace (boundaryInfinityCode site) s)
      (execute (boundaryInfinityCode site) s) ∧
      BoundaryInfinityFacts base site s (execute (boundaryInfinityCode site) s) := by
  obtain ⟨grants,facts⟩ := boundary_infinity_data base s a site pc live pool destination lo hi loAway hiAway read write
  refine ⟨?_,facts⟩
  rw [← trace_profile_agreement]
  exact fragment_replay (boundary_infinity_checked site).2 pc code rights grants facts.live

theorem seed_replay {base : Val} {a : Authority} (s : Cpu) (pc : s.rip = base+190#64)
    (live : s.ms = none) (code : loaded instructions base s) (rights : CodeAuthority instructions base a) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace seedCounter s) (execute seedCounter s) := by
  have running : (execute seedCounter s).ms = none := by rw [seed_counter_state s live]; exact live
  rw [← trace_profile_agreement]
  exact fragment_replay adx_boundary_checked.2.2.2.2.2.1 pc code rights ⟨⟨[],rfl,by simp⟩,trivial⟩ running

theorem restore_replay {base : Val} {a : Authority} (initial s : Cpu)
    (pc : s.rip = base+687#64) (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (ready : ReturnReady initial s)
    (read : ∀ i < 56, canonical (s.regs.get .rsp+440#64+BitVec.ofNat 64 i) = true ∧
      a.readable (s.regs.get .rsp+440#64+BitVec.ofNat 64 i)) :
    LinkedReplay (family base) a s (Crypto.BlsG1Mul.Standard.X86_64.parentTrace restoreCaller s) (execute restoreCaller s) ∧
      Returned initial s (execute restoreCaller s) := by
  have facts := restore_effect initial s ready
  refine ⟨?_,facts⟩
  rw [← trace_profile_agreement]
  exact fragment_replay adx_boundary_checked.2.2.2.2.2.2.2.2.2.2 pc code rights (restore_data s a ready.live read) facts.live

end ADX

#print axioms capture_replay
#print axioms infinity_replay
#print axioms seed_replay
#print axioms restore_replay
#print axioms ADX.capture_replay
#print axioms ADX.infinity_replay
#print axioms ADX.seed_replay
#print axioms ADX.restore_replay
end Crypto.BlsG1Mul.Standard.X86_64
