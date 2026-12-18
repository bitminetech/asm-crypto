import Proofs.BlsAggregate.RISCVRotationTrace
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

theorem gate_path (base : Addr) (s : CPU) (pc : s.pc = base + 194#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations gate s) (execute gate s) := by
  exact fragment_replay (ops := gate) (off := 194) (by decide +kernel) pc code rights
    (by rw [gate_bytes];exact ⟨rfl,trivial⟩)

theorem rotation_path (base : Addr) (s : CPU) (pc : s.pc = base + 206#64)
    (code : Loaded riscvInstructions base s.mem) (rights : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (rotationTrace s) (rotate s) := by
  obtain ⟨_,_,_,_,_,_,m,p⟩ := exchange_effect s
  have first := fragment_replay (ops := exchange) (off := 206) (by decide +kernel) pc code rights
    (by rw [exchange_bytes];exact ⟨rfl,rfl,rfl,trivial⟩)
  exact chain first (fragment_replay (s := execute exchange s) (ops := iterate) (off := 212)
    (by decide +kernel) (by rw [p,pc,BitVec.add_assoc];rfl) (by rw [m];exact code)
    ⟨rights.align,by rw [m];exact rights.executable⟩
    (by rw [iterate_bytes];exact ⟨rfl,rfl,rfl,trivial⟩))

#print axioms gate_path
#print axioms rotation_path

end Crypto.BlsAggregate.RISCV64
