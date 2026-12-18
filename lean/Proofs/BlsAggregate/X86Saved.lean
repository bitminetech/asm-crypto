import Proofs.BlsAggregate.X86Entry
import Proofs.BlsAggregate.Preservation

namespace Crypto.BlsAggregate.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 3100000

def Placed (s : Cpu) := Placement (layoutAt s) (header s) (output s) (oneLiteral s.rip)

theorem saved_frame (s : Cpu) (space : (layoutAt s).Good) :
    Saved (layoutAt s) (byteView s.mem) (byteView (pushedMemory s 6)) := by
  have fits : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    simp only [layoutAt,Stack.bytes]
    decide
  have v : (layoutAt s).savedArea.Valid := space.extent _ _ fits
  constructor
  intro p away
  have delta := caller_outside_delta _ v p away
  rw [space.saved_eq] at delta
  have eq := Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p delta
  rw [Crypto.HMACSHA256.X86_64.frame_saved_memory] at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem intact (s : Cpu) (v : Placed s) :
    Header.read (byteView (pushedMemory s 6)) (listBase s) = header s := by
  have g := saved_frame s v.good
  exact v.input.read_eq (g.input v (Preserves.refl _ _))

theorem started (s : Cpu) (v : Placed s)
    (lit : literal (byteView s.mem) (oneLiteral s.rip).base)
    (t : Arm64.Memory) (init : t = Crypto.BlsG2Uncompress.infinityStores (byteView (pushedMemory s 6)) (layoutAt s).low (oneLiteral s.rip).base) :
    Preserves (layoutAt s) (byteView (pushedMemory s 6)) t ∧
    Crypto.BlsG2Mul.Holds t ((layoutAt s).address false) EthLib.Cryptography.Bls.G1.zero :=
  (saved_frame s v.good).start v lit init

#print axioms saved_frame
#print axioms intact
#print axioms started

end Crypto.BlsAggregate.X86_64
