import Proofs.BlsFpPow.X86Invocation
import Proofs.Poly1305.X86MacStart
import Proofs.KzgFrInverse.X86CopySupport
import Proofs.X25519Invert.X86BoundaryGrants

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64
  (DataGrants DataPermitted data_grants_append push_grants callerEnter leaWord move)

private theorem capture_grants {base : Val} (c : Invocation base) :
    DataGrants c.authority capture c.cpu := by
  rw [capture, data_grants_append, callerEnter, data_grants_append]
  refine ⟨⟨push_grants _ _ _ c.active ?_, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩, ?_⟩
  · intro i hi j hj _
    have limit : i < 48 := hi
    have dst : c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        (frame c.cpu).base + BitVec.ofNat 64 (928 - i + j) := by
      change c.cpu.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 936#64 + BitVec.ofNat 64 (928 - i + j)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    rw [dst]
    exact c.stackWrite _ (caller_region_contains_offset _ c.frame_valid _ (by change _ < 936; omega))
  · repeat' first | exact True.intro | refine ⟨⟨[], rfl, by simp⟩, ?_⟩

theorem capture_replay_exact {base : Val} (c : Invocation base) :
    WrapperReplay base c.authority c.cpu (Crypto.X25519.Mul.X86_64.publicEvents capture c.cpu) (captureState c.cpu) := by
  have effects := capture_effect c.cpu c.active
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  rw [← effects.1]
  apply replay_fragment_events entry_exit_spans.1 pc c.image c.wrapperRights (capture_grants c)
  exact (congrArg Cpu.ms effects.1).trans effects.2.active

theorem capture_replay {base : Val} (c : Invocation base) :
    ∃ events, WrapperReplay base c.authority c.cpu events (captureState c.cpu) := by
  exact ⟨_, capture_replay_exact c⟩

theorem word_access (region : Region) (a : Authority) (writing : Bool) (off : Nat)
    (valid : region.Valid) (fits : off + 8 ≤ region.bytes)
    (allow : ∀ p, region.Contains p → canonical p = true ∧
      (if writing then a.writable p else a.readable p)) :
    DataPermitted a ⟨writing, region.base + BitVec.ofNat 64 off, 8⟩ := by
  rintro _ ⟨j, hj, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply allow
  exact caller_region_contains_offset _ valid _ (by change j < 8 at hj; omega)

theorem static_copy_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (read : ∀ i < 6, DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩)
    (write : ∀ i < 6, DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a staticCopy s := by
  apply Crypto.X25519.Invert.X86_64.copy_grants _ _ _ _ 0 0 _ _ _ live (by decide) (by decide)
  · intro i hi
    simpa using read i hi
  · intro i hi
    simpa using write i hi

theorem moving_copy_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (read : ∀ i < 6, DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 (8 * i), 8⟩)
    (write : ∀ i < 6, DataPermitted a ⟨true, s.regs.get .rdx + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a (movingCopy 6) s :=
  Crypto.Kzg.FrInverse.X86_64.copy_grants 6 s live read write

private theorem relative_effect (s : Cpu) (dst : GPR) (d : Val) (live : s.ms = none) :
    step ⟨.lea .q dst (relative d), 7⟩ s = { s with
      regs := s.regs.set dst (s.rip + 7#64 + d), rip := s.rip + 7#64 } := by
  rw [step_lea _ _ _ live rfl]
  simp [Value.writeView_q, relative, Ea.offset, BitVec.add_comm]

structure CopyPointers (s t : Cpu) (src dst : Val) (length : Nat) : Prop where
  source : t.regs.get .rcx = src
  destination : t.regs.get .rdx = dst
  other : ∀ r, r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  active : t.ms = none
  pc : t.rip = s.rip + BitVec.ofNat 64 length

theorem one_pointer_effect (s : Cpu) (base : Val) (off size : Nat)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off)
    (forward : off + 7 ≤ x86OneDelta) :
    CopyPointers s (execute (onePointers off size) s) (oneAddress base)
      (s.regs.get .rsp + BitVec.ofNat 64 size) (7 + if size = 0 then 4 else 5) := by
  let literal : Cpu := { s with
    regs := s.regs.set .rcx (s.rip + 7#64 + BitVec.ofNat 64 (x86OneDelta - (off + 7)))
    rip := s.rip + 7#64 }
  have first := relative_effect s .rcx (BitVec.ofNat 64 (x86OneDelta - (off + 7))) live
  have second := lea_word_effect literal .rdx .rsp (BitVec.ofNat 64 size)
    (if size = 0 then 4 else 5) live
  change CopyPointers s (step (leaWord .rdx .rsp _ _) (step ⟨.lea .q .rcx (relative _), 7⟩ s)) _ _ _
  rw [show step ⟨.lea .q .rcx (relative (BitVec.ofNat 64 (x86OneDelta - (off + 7)))), 7⟩ s = literal from first, second]
  constructor
  · simp only [literal, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same]
    rw [oneAddress, pc, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← Nat.add_assoc, Nat.add_sub_of_le forward]
  · simp [literal, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp)]
  · intro r rcx rdx
    simp [literal, Regs.get_set_ne _ _ _ _ rcx.symm, Regs.get_set_ne _ _ _ _ rdx.symm]
  · rfl
  · exact live
  · change s.rip + 7#64 + BitVec.ofNat 64 (if size = 0 then 4 else 5) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]


theorem input_pointer_effect (s : Cpu) (live : s.ms = none) :
    CopyPointers s (execute inputPointers s) (s.regs.get .rsi) (s.regs.get .rsp + 96#64) 8 := by
  let input : Cpu := { s with regs := s.regs.set .rcx (s.regs.get .rsi + 0#64), rip := s.rip + 3#64 }
  have first : step (leaWord .rcx .rsi 0#64 3) s = input := lea_word_effect _ _ _ _ _ live
  have second := lea_word_effect input .rdx .rsp 96#64 5 live
  change CopyPointers s (step (leaWord .rdx .rsp 96#64 5) (step (leaWord .rcx .rsi 0#64 3) s)) _ _ _
  rw [first, second]
  constructor
  · simp [input, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx), Regs.get_set_same]
  · simp [input, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rsp), Regs.get_set_same]
  · intro r rcx rdx
    simp [input, Regs.get_set_ne _ _ _ _ rcx.symm, Regs.get_set_ne _ _ _ _ rdx.symm]
  · rfl
  · exact live
  · change s.rip + 3#64 + 5#64 = s.rip + 8#64
    rw [BitVec.add_assoc]
    rfl

set_option maxRecDepth 18000 in
theorem copy_sites :
    checkedFragment 23 (onePointers 23 48) = true ∧ checkedFragment 35 staticCopy = true ∧
    checkedFragment 81 inputPointers = true ∧ checkedFragment 89 (movingCopy 6) = true ∧
    checkedFragment 257 (onePointers 257 0) = true ∧ checkedFragment 268 staticCopy = true ∧
    checkedFragment 336 (movingCopy 6) = true ∧ checkedFragment 556 (movingCopy 6) = true := by
  decide +kernel

theorem one_pointer_grants (a : Authority) (s : Cpu) (off size : Nat) :
    DataGrants a (onePointers off size) s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem input_pointer_grants (a : Authority) (s : Cpu) :
    DataGrants a inputPointers s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

end Crypto.BlsFpPow.X86_64
