import Proofs.BlsAggregate.RISCVEntry
import Proofs.BlsAggregate.Preservation

namespace Crypto.BlsAggregate.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 3100000

def Placed (s : CPU) := Placement (layoutAt s) (header s) (output s) (oneLiteral s.pc)

theorem saved_frame (s : CPU) (space : (layoutAt s).Good) :
    Saved (layoutAt s) s.mem (saved s).mem := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  constructor
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p (Nat.le_trans (by decide : 13*8 ≤ 112) delta)

theorem intact (s : CPU) (v : Placed s) :
    Header.read (saved s).mem (listBase s) = header s := by
  have g := saved_frame s v.good
  exact v.input.read_eq (g.input v (Preserves.refl _ _))

theorem started (s : CPU) (v : Placed s)
    (lit : literal s.mem (oneLiteral s.pc).base)
    (t : Arm64.Memory) (init : t = Crypto.BlsG2Uncompress.infinityStores (saved s).mem (layoutAt s).low (oneLiteral s.pc).base) :
    Preserves (layoutAt s) (saved s).mem t ∧
    Crypto.BlsG2Mul.Holds t ((layoutAt s).address false) EthLib.Cryptography.Bls.G1.zero :=
  (saved_frame s v.good).start v lit init

#print axioms saved_frame
#print axioms intact
#print axioms started

end Crypto.BlsAggregate.RISCV64
