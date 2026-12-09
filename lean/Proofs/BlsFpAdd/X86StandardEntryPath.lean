import Proofs.BlsFpAdd.X86StandardPath

namespace Crypto.BlsFpAdd.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd.X86_64 (Replay loaded DataGrants checkFragment fragment_replay dataAccesses)

private theorem entry_checked : checkFragment x86Instructions 0 entryMoves = true := by decide +kernel

private theorem entry_data (access : Authority) (s : Cpu) : DataGrants access entryMoves s := by
  change DataGrants access [⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩] s
  simp (config := {decide := true}) [DataGrants, execute, dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess]

structure EntryGrants (base : Val) (authority : Authority) (s : Cpu) : Prop where
  code : ∀ j < Crypto.Keccak256.byteLength x86Instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  left : ∀ j < 48, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  right : ∀ j < 48, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rsi + BitVec.ofNat 64 j)
  constants : ∀ j < 48, canonical ((base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j) = true ∧
    authority.readable ((base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 j)
  outputWrite : ∀ j < 48, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
    authority.writable (s.regs.get .rdx + BitVec.ofNat 64 j)
  outputRead : ∀ j < 48, canonical (s.regs.get .rdx + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rdx + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    authority.readable (s.regs.get .rsp + BitVec.ofNat 64 j)

theorem core_grants {base : Val} {authority : Authority} {s : Cpu} (live : s.ms = none)
    (g : EntryGrants base authority s) : Grants base authority 12 (execute entryMoves s) := by
  obtain ⟨dst, left, right, stack, _, _, _⟩ := prefix_effect s live
  refine ⟨g.code, ?_, ?_, g.constants, ?_, ?_, ?_⟩
  · intro _ j bound; simpa only [inputAddr, left] using g.left j bound
  · intro _ j bound; simpa only [rightAddr, right] using g.right j bound
  · intro j bound; simpa only [resultAddr, dst] using g.outputWrite j bound
  · intro j bound; simpa only [resultAddr, dst] using g.outputRead j bound
  · intro j bound; simpa only [stackAddr, stack] using g.link j bound

theorem entry_path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded x86Instructions base s) (live : s.ms = none)
    (entry : CodeAuthority x86Instructions base authority)
    (grants : EntryGrants base authority s) :
    ∃ events, Replay x86Instructions base authority s fullCode events (execute fullCode s) := by
  obtain ⟨_, _, _, _, mem, active, atPC⟩ := prefix_effect s live
  obtain ⟨frontEvents, front⟩ := fragment_replay entry_checked (by simpa using pc) image entry
    (entry_data authority s) active
  have loadedCore : loaded x86Instructions base (execute entryMoves s) := by
    intro j inside
    change UInt8.ofBitVec ((execute entryMoves s).mem.read (base + BitVec.ofNat 64 j)) = _
    rw [mem]
    exact image j inside
  obtain ⟨backEvents, back⟩ := path (by rw [atPC, pc]) loadedCore active (core_grants live grants) entry.separate
  refine ⟨frontEvents ++ backEvents, ?_⟩
  simpa only [fullCode, program, execute, List.foldl_append] using front.append back

#print axioms entry_path
end Crypto.BlsFpAdd.X86_64.Standard
