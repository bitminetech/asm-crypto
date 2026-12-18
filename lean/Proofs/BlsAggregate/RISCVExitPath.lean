import Proofs.BlsAggregate.RISCVExit
import Proofs.BlsAggregate.RISCVLaunch

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.RISCV64 (Addr)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsAggregate.Image

theorem empty_path (base : Addr) (s : CPU) (pc : s.pc = base + 234#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations emptyList s) (execute emptyList s) := by
  exact fragment_replay (ops := emptyList) (off := 234) (by decide +kernel) pc code rights
    (by rw [empty_bytes];exact ⟨rfl,rfl,trivial⟩)

theorem invalid_path (base : Addr) (s : CPU) (pc : s.pc = base + 238#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations invalidSignature s) (execute invalidSignature s) := by
  exact fragment_replay (ops := invalidSignature) (off := 238) (by decide +kernel) pc code rights
    (by rw [invalid_bytes];exact ⟨rfl,trivial⟩)

theorem success_path (base : Addr) (s : CPU) (pc : s.pc = base + 230#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations success s) (execute success s) := by
  exact fragment_replay (ops := success) (off := 230) (by decide +kernel) pc code rights
    (by rw [success_bytes];exact ⟨rfl,rfl,trivial⟩)

#print axioms empty_path
#print axioms invalid_path
#print axioms success_path

end Crypto.BlsAggregate.RISCV64
