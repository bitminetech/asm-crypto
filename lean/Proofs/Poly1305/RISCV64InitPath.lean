import Proofs.Poly1305.RISCV64LeafPath

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

def initImage : LeafImage := ⟨initInstructions, 11#5, 10#5, 32, 64, .byte⟩

abbrev keyPtr := initImage.source
abbrev statePtr := initImage.target
abbrev InitGrants := LeafGrants initImage
abbrev SameInitAddresses := SameLeafAddresses initImage

theorem initImage_size : initImage.size = initSize := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 33000000 in
private theorem initPath_checked : checkLeafPath initImage 0 initProgram = true := by decide +kernel

theorem init_replay {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded initInstructions base s)
    (entry : InitGrants base s) : ∃ events, Replay initInstructions base s initProgram events (execute initProgram s) :=
  leaf_fragment initImage initPath_checked (by simpa using pc) code entry

theorem init_public_trace {base : Addr} {s t outS outT : CPU} {left right : List (List Access)}
    (one : Replay initInstructions base s initProgram left outS)
    (other : Replay initInstructions base t initProgram right outT) (same : SameInitAddresses s t) : left = right :=
  leaf_fragment_public initImage one other same initPath_checked

end Crypto.Poly1305.RISCV64
