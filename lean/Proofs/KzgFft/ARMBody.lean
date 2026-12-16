import Proofs.KzgFft.MachineLoop
import Proofs.KzgFft.Stages
import Proofs.KzgFft.ARMCopyStep

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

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
    have dst : lowAddress (s false) = lowAddress (s true) := by
      rw [copy_target (u false),copy_target (u true),w.agreement.req]
    have sp : (s false).sp = (s true).sp := by
      rw [(u false).running.regs.stack,(u true).running.regs.stack,w.agreement.stack]
    obtain ⟨r,w1⟩ := copy_blocks (u false) (ok false)
    obtain ⟨d,w2⟩ := copy_blocks (u true) (ok true)
    obtain ⟨eq,le⟩ := copy_trace pc sp dst r w1 d w2
    exact bounded (by decide : 12 ≤ 100) (paired (events := fun i => decodedEvents copy (s i))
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
    have dst : scaleAddress (s false) = scaleAddress (s true) := by
      rw [scaleCopy_target (u false),scaleCopy_target (u true),w.agreement.req]
    have sp : (s false).sp = (s true).sp := by
      rw [(u false).running.regs.stack,(u true).running.regs.stack,w.agreement.stack]
    obtain ⟨r,w1⟩ := scaleCopy_blocks (u false) (ok false)
    obtain ⟨d,w2⟩ := scaleCopy_blocks (u true) (ok true)
    have eq : decodedEvents scaleCopy (s false) = decodedEvents scaleCopy (s true) := by
      rw [scale_part _ (u false).running.aligned r w1,scale_part _ (u true).running.aligned d w2,pc,sp,dst]
    have le : (decodedEvents scaleCopy (s false)).length ≤ 12 := by
      rw [scale_part _ (u false).running.aligned r w1]
      simp [scaleEvents]
    exact bounded (by decide : 12 ≤ 100) (paired (events := fun i => decodedEvents scaleCopy (s i))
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
end Crypto.Kzg.Fft.ARM64
