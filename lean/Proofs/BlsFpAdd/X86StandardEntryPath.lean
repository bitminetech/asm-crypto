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

theorem entry_path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (image : loaded x86Instructions base s) (live : s.ms = none)
    (entry : CodeAuthority x86Instructions base authority)
    (core : Grants base authority 12 (execute entryMoves s)) :
    ∃ events, Replay x86Instructions base authority s fullCode events (execute fullCode s) := by
  obtain ⟨_, _, _, _, mem, active, atPC⟩ := prefix_effect s live
  obtain ⟨frontEvents, front⟩ := fragment_replay entry_checked (by simpa using pc) image entry
    (entry_data authority s) active
  have loadedCore : loaded x86Instructions base (execute entryMoves s) := by
    intro j inside
    change UInt8.ofBitVec ((execute entryMoves s).mem.read (base + BitVec.ofNat 64 j)) = _
    rw [mem]
    exact image j inside
  obtain ⟨backEvents, back⟩ := path (by rw [atPC, pc]) loadedCore active core entry.separate
  refine ⟨frontEvents ++ backEvents, ?_⟩
  simpa only [fullCode, program, execute, List.foldl_append] using front.append back

#print axioms entry_path
end Crypto.BlsFpAdd.X86_64.Standard
