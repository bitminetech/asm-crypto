import Proofs.KzgBitReversal.X86Native
import Proofs.KzgBitReversal.X86InvocationTrace

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.X86_64 (Event)

def entered (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rsi (s.mem.readSize .q (s.regs.get .rsi))).set .rdx
      (s.mem.readSize .q (s.regs.get .rdx))
    rip := s.rip + 6}

theorem enter_effect (s : Cpu) (live : s.ms = none) : execute prepareInputs s = entered s := by
  change step (loadWord .rdx .rdx 0 3) (step (loadWord .rsi .rsi 0 3) s) = _
  rw [read_word_state _ _ _ live, read_word_state _ .rdx .rdx (by exact live)]
  simp (config := {decide := true}) [entered, BitVec.add_assoc, Regs.get_set_ne]

theorem input_data (authority : Authority) (s : Cpu) (live : s.ms = none)
    (length : WordGrant authority false (s.regs.get .rsi))
    (stride : WordGrant authority false (s.regs.get .rdx)) : DataGrants authority prepareInputs s := by
  refine ⟨one_access _ _ _ false _ (load_access _ _ _ _) length, ?_⟩
  change DataGrants authority [loadWord .rdx .rdx 0 3] (step (loadWord .rsi .rsi 0 3) s)
  rw [read_word_state _ _ _ live]
  refine ⟨one_access _ _ _ false _ (load_access _ _ _ _) ?_, trivial⟩
  simpa (config := {decide := true}) [Regs.get_set_ne] using stride

theorem enter_replay {base : Val} {authority : Authority} (s : Cpu) (pc : s.rip = base)
    (live : s.ms = none) (image : loaded x86Instructions base s) (code : CodeGrants base authority)
    (length : WordGrant authority false (s.regs.get .rsi))
    (stride : WordGrant authority false (s.regs.get .rdx)) :
    ∃ events, Replay x86Instructions base authority s prepareInputs events (entered s) := by
  have physical : checkFragment 0 prepareInputs = true := by decide +kernel
  have start : s.rip = base + BitVec.ofNat 64 0 := by simpa using pc
  have finalLive : (execute prepareInputs s).ms = none := by rw [enter_effect s live]; exact live
  obtain ⟨events, path⟩ := fragment_replay physical start image code (input_data authority s live length stride) finalLive
  exact ⟨events, (enter_effect s live) ▸ path⟩

theorem enter_observes (s : Cpu) (live : s.ms = none) :
    observations prepareInputs s =
      [(s.rip, loadWord .rsi .rsi 0 3, [⟨false, s.regs.get .rsi, 8⟩]),
       (s.rip + 3#64, loadWord .rdx .rdx 0 3, [⟨false, s.regs.get .rdx, 8⟩])] := by
  simp only [prepareInputs, observations, load_access, Option.getD_some]
  rw [read_word_state _ _ _ live]
  simp (config := {decide := true}) [Regs.get_set_ne]

end Crypto.KzgBitReversal.X86_64
