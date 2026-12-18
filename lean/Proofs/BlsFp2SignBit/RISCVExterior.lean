import Proofs.BlsFp2SignBit.RISCVReplay
import Proofs.BlsFp2SignBit.RISCVResources

namespace Crypto.BlsFp2SignBit.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width Instruction memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.ARM64.Imported (address_reconstruct cells_write8_outside write32_cells_outside write64_cells_outside)

theorem LinkedRun.outside {base : Addr} {s t : CPU} {seen : List (List Access)}
    (run : LinkedRun base s seen t) (p : Addr) (apart : ∀ e ∈ seen, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | segment head _ ih =>
    exact (ih (fun e h a ha => apart e (List.mem_append_right _ h) a ha)).trans
      (replay_outside head p (fun e h a ha => apart e (List.mem_append_left _ h) a ha))

theorem LinkedRun.permissions {base : Addr} {s t : CPU} {seen : List (List Access)}
    (run : LinkedRun base s seen t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | done => rfl
  | segment head _ ih => exact ih.trans (replay_permissions head p)

end Crypto.BlsFp2SignBit.RISCV64
