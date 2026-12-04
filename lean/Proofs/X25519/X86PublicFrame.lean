import Proofs.X25519.X86InputReplay
import Proofs.X25519.X86EpilogueReplay
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.AES128CTR.X86_64 (observations caller_enter_public caller_return_public)

theorem prologue_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    straightEvents saveFrame s = straightEvents saveFrame t := by
  have h (u : Cpu) : straightEvents saveFrame u = observations saveFrame u := rfl
  rw [h, h]
  exact caller_enter_public 520#64 7 pc stack liveS liveT

theorem epilogue_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    epilogueEvents s = epilogueEvents t := by
  have h (u : Cpu) : epilogueEvents u = observations restoreFrame u := rfl
  rw [h, h]
  exact caller_return_public 520#64 7 pc stack liveS liveT

end Crypto.X25519.Ladder.X86_64
