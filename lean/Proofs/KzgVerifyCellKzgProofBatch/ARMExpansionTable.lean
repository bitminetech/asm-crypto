import Proofs.KzgVerifyCellKzgProofBatch.DomainResult
import Proofs.KzgVerifyCellKzgProofBatch.ARMExpansionPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open RootsOfUnity (outputRegion)

variable {c : Context} {s t u : State} {xs log ys events : Log}
  {j : First c s} {k : Second c t}

attribute [local irreducible] args launch

theorem Second.dest (a : Second c t) : a.call.cpu.readReg64 .x0 = t.readReg64 .x24 := by
  rw [a.machine]
  exact a.ready.fields.2.1

theorem Second.extent (a : Second c t) :
    (outputRegion (t.readReg64 .x24) 8192).Valid := by
  have valid := a.call.extent
  rw [a.bits,a.stride] at valid
  rw [← a.dest]
  exact valid

theorem Second.keep (a : Second c t) (p : Address)
    (_inside : (outputRegion (t.readReg64 .x24) 8192).Contains p) :
    a.call.cpu.mem.cells p = t.mem.cells p := by
  rw [a.machine,a.ready.stable]

theorem Reversal.domain (h : Natural j xs log t) (r : Reversal k ys events u) :
    Shifts.TableReady (s.readReg64 .x24) u.mem := by
  have work : t.readReg64 .x24 = s.readReg64 .x24 := h.back.2.2.2.2.2.2.2.1
  have eq := r.body.entries
  rw [k.dest] at eq
  have natural := h.prefix
  rw [← work] at natural ⊢
  exact Shifts.prepare k.extent natural k.keep eq

#print axioms Second.dest
#print axioms Second.extent
#print axioms Second.keep
#print axioms Reversal.domain
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Expansion
