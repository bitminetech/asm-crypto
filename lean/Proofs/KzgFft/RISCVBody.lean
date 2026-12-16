import Proofs.KzgFft.MachineLoop
import Proofs.KzgFft.Stages
import Proofs.KzgFft.RISCVCopyStep

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.Kzg.BatchInverse (stored_transfer scaled)
open Crypto.HMACSHA256 (regionSlice)
variable {j : Nat} {z : Cursor}

namespace Joint

variable {w : Joint} {s : States}

attribute [local irreducible] copyEnd scaleCopyEnd

theorem copying (h : w.model.holds s (.copy z)) (hj : (low (2^z.d) z.j) < w.req.n) :
    ∃ t, w.model.Step s t ∧ w.model.holds t (.latch z) ∧
      ∀ b, Stored (slot w.req.state (low (2^z.d) z.j)) (w.model.memory s b) (w.model.memory t b)
        (residue (w.model.memory s b) (acc w.frame).base) := by
  have u (b : Bool) := atBoth h b
  have ok (b : Bool) : (low (2^z.d) z.j) < (w.ctx b).req.n := by rw [w.req_eq];exact hj
  have a (b : Bool) := copy_step (u b) (ok b)
  refine ⟨fun b => copyEnd (s b),?_,fun b => (a b).1,?_⟩
  · have pc : (s false).pc = (s true).pc := by rw [(u false).pc,(u true).pc,w.agreement.base]
    have dst : dest (s false) false = dest (s true) false := by
      rw [copy_target (u false),copy_target (u true),w.agreement.req]
    obtain ⟨eq,le⟩ := move_trace false pc (by rw [copy_source (u false),copy_source (u true),w.agreement.stack]) dst
    exact bounded (by decide : 30 ≤ 100) (paired (events := fun i => moveEvents false (s i))
      eq (fun i => (a i).2.1) le)
  · intro b
    have store := (a b).2.2
    rw [w.req_eq,w.stack_eq] at store
    exact store

theorem scalingCopy (h : w.model.holds s (.scaleCopy j)) (hj : (j) < w.req.n) :
    ∃ t, w.model.Step s t ∧ w.model.holds t (.scaleLatch j) ∧
      ∀ b, Stored (slot w.req.state (j)) (w.model.memory s b) (w.model.memory t b)
        (residue (w.model.memory s b) (temp w.frame).base) := by
  have u (b : Bool) := atBoth h b
  have ok (b : Bool) : (j) < (w.ctx b).req.n := by rw [w.req_eq];exact hj
  have a (b : Bool) := scaleCopy_step (u b) (ok b)
  refine ⟨fun b => scaleCopyEnd (s b),?_,fun b => (a b).1,?_⟩
  · have pc : (s false).pc = (s true).pc := by rw [(u false).pc,(u true).pc,w.agreement.base]
    have dst : dest (s false) true = dest (s true) true := by
      rw [scaleCopy_target (u false),scaleCopy_target (u true),w.agreement.req]
    obtain ⟨eq,le⟩ := move_trace true pc (by rw [scaleCopy_source (u false),scaleCopy_source (u true),w.agreement.stack]) dst
    exact bounded (by decide : 30 ≤ 100) (paired (events := fun i => moveEvents true (s i))
      eq (fun i => (a i).2.1) le)
  · intro b
    have store := (a b).2.2
    rw [w.req_eq,w.stack_eq] at store
    exact store

theorem operations (w : Joint) : w.model.Operations where
  call := call
  locate := locate
  copy := copying
  write := write
  factor := factor
  scaleCopy := scalingCopy

theorem body (w : Joint) : w.model.asLoop.Steps :=
  Engine.steps w.ordinary w.operations

#print axioms operations
#print axioms body
end Joint
end Crypto.Kzg.Fft.RISCV64
