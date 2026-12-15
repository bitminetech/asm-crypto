import Proofs.BlsAggregateKeys.ARMEntry
import Proofs.BlsAggregateKeys.Preservation

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64 (State)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 3100000

def Placed (s : State) := Placement (layoutAt s) (header s) (output s) (oneLiteral s.pc)

theorem saved_frame (s : State) (space : (layoutAt s).Good) :
    Saved (layoutAt s) s.mem (frameMem s 96#64) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  constructor
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  exact writeWords_outside _ _ _ 12 p delta

theorem intact (s : State) (v : Placed s) :
    Header.read (frameMem s 96#64) (listBase s) = header s := by
  have g := saved_frame s v.good
  exact v.input.read_eq (g.input v (Preserves.refl _ _))

theorem started (s : State) (v : Placed s)
    (lit : literal s.mem (oneLiteral s.pc).base)
    (t : Arm64.Memory) (init : t = install (frameMem s 96#64) (layoutAt s).low (oneLiteral s.pc).base) :
    Preserves (layoutAt s) (frameMem s 96#64) t ∧
    Crypto.BlsG1Double.pointValue t (layoutAt s).low =
      Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.zero :
        EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp) :=
  (saved_frame s v.good).start v lit init

end Crypto.BlsAggregateKeys.ARM64
