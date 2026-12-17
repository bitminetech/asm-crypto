import Proofs.KzgProofImpl.ARMStage
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

private theorem header_ok : Crypto.Poly1305.ARM64.checkStraightLine wrapper 68 header = true := by decide +kernel

theorem Running.header_path (h : Running c s) (init : Initialized c.entry s) (p : s.pc = c.base + 68#64) :
    c.Path s (decodedEvents header s) (runDecoded header s) := by
  have a := h.active.ready
  have b := h.header_stage init p
  exact segment (header_ok) p a.code b.live

theorem Running.domainArgs_path (h : Running c s) (p : s.pc = c.base + 80#64) :
    c.Path s (decodedEvents domainArgs s) (runDecoded domainArgs s) := by
  have a := h.active.ready
  have b := h.domainArgs_stage p
  exact segment (fragments.domainArgsOK) p a.code b.live

theorem Running.hitArgs_path (h : Running c s) (p : s.pc = c.base + 220#64) :
    c.Path s (decodedEvents hitArgs s) (runDecoded hitArgs s) := by
  have a := h.active.ready
  have b := h.hitArgs_stage p
  exact segment (fragments.hitArgsOK) p a.code b.live

theorem Running.linearArgs_path (h : Running c s) (p : s.pc = c.base + 292#64) :
    c.Path s (decodedEvents linearArgs s) (runDecoded linearArgs s) := by
  have a := h.active.ready
  have b := h.linearArgs_stage p
  exact segment (fragments.linearArgsOK) p a.code b.live

end Crypto.Kzg.ProofImpl.ARM64
