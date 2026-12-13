import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.KzgShiftVals.RISCVLoopState

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (Op execute Replay CodeGrants loaded checkFragment fragment_replay)

theorem test_replay {base : Addr} {s : CPU} (pc : s.pc = base + BitVec.ofNat 64 0x44)
    (image : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s) :
    Path base s (Crypto.Poly1305.RISCV64.observations testIndex s) (tested s) := by
  obtain ⟨events, replay⟩ :=
    fragment_replay (ops := testIndex) (by decide +kernel) pc image rights ⟨rfl, trivial⟩
  exact replay.observations_eq ▸ Path.single .shift replay

theorem advance_replay {base : Addr} {s : CPU} (pc : s.pc = base + BitVec.ofNat 64 0x9a)
    (image : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s) :
    Path base s (Crypto.Poly1305.RISCV64.observations nextIndex s) (advanced s) := by
  obtain ⟨events, replay⟩ :=
    fragment_replay fragments_checked.2.2.2.2.2.1 pc image rights ⟨rfl, rfl, trivial⟩
  exact replay.observations_eq ▸ Path.single .shift replay

theorem checked_branch {base : Addr} {c : Invocation base} {s : CPU} {i : Nat} (loop : LoopAt c s i) :
    Path base s (Crypto.Poly1305.RISCV64.observations testIndex s) (tested s) ∧
      (tested s).pc = base + (if i = c.n then 0x9e#64 else 0x48#64) := by
  exact ⟨test_replay loop.pc (loop.loaded .shift) (loop.executable .shift), test_pc loop.pc loop.index loop.count loop.range (count_fits c.valuesValid)⟩

theorem branch_memory (s : CPU) : (tested s).mem = s.mem := by
  rw [test_effect]
  rfl

end Crypto.Kzg.ShiftVals.RISCV64
