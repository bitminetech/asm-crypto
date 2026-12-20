import Proofs.KzgValidateG1.RISCVSerial
import Proofs.BlsCoreVerify.RISCVKeyPatch

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Point

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.KzgValidateG1.RISCV64
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsKeyValidate.RISCV64 (shifted rejoin_run)
open Crypto.BlsCoreVerify.RISCV64.Stages (key_perm key_tracked key_reads keyAfter key_inside key_outside Log Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Crypto.ARM64.Imported (CellsOnRange canRead_cells_eq)

variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick offset : Nat} {m n : Machine}
  {s t a b : CPU} {es : List Event} {sc small : BorrowScope} {ctx : Ambient sc}

theorem wrapper_shift {incl : ∀ p, Q p → P p}
    (r : WrapperRun (restrictSchedule (shifted env offset) incl) tick m s es n t) :
    WrapperRun env (offset + tick) m s es n t := by
  induction r with
  | nil => exact .nil ..
  | cons inst _ ih =>
    rw [← Nat.add_assoc] at ih
    exact .cons ⟨inst.projected,inst.observes,inst.effect,inst.related,inst.system⟩ ih

theorem execution_shift {incl : ∀ p, Q p → P p}
    (r : Execution (restrictSchedule (shifted env offset) incl) tick m s es n t) :
    Execution env (offset + tick) m s es n t := by
  cases r with
  | wrapper run => exact .wrapper (wrapper_shift run)
  | called first child last =>
    have mid := rejoin_run child
    have tail := wrapper_shift last
    simp only [← Nat.add_assoc] at mid tail
    exact .called (wrapper_shift first) mid tail

theorem wrapper_perm (r : WrapperRun env tick m s es n t) (p : Addr) (held : P p) :
    t.mem.perm p = s.mem.perm p := by
  induction r with
  | nil => rfl
  | @cons op tick m n f s t out e es inst later ih =>
    have here := op.permission (s.write (env.advance tick s)) p
    rw [inst.effect] at here
    refine ih.trans (here.trans ?_)
    change (env.advance tick s).perm p = s.mem.perm p
    rw [Arm64.Memory.perm,Arm64.Memory.perm,env.preserves tick s p held]

theorem exec_perm (r : Execution env tick m s es n t) (p : Addr) (held : P p) :
    t.mem.perm p = s.mem.perm p := by
  cases r with
  | wrapper run => exact wrapper_perm run p held
  | called first child last =>
    exact (wrapper_perm last p held).trans ((key_perm child p held).trans (wrapper_perm first p held))

theorem exec_reads (r : Execution env tick m s es n t) (p : Addr) (held : P p) :
    s.mem.canRead p 1 = true → t.mem.canRead p 1 = true := by
  cases r with
  | wrapper run => exact (run.grants p held).2
  | called first child last =>
    exact fun h => (last.grants p held).2 (((key_tracked child).grants p held).2 ((first.grants p held).2 h))

def row : Event → List Observation
  | .baseline xs => xs.map .native
  | .halfword pc addr => [.native (.fetch pc 4), .halfwordRead addr]

theorem row_event (e : Event) : (row e).map Observation.event = e.accesses := by
  cases e with
  | baseline xs => simp only [row,List.map_map];rfl
  | halfword => rfl

theorem allowed (inc : Included small sc) (own : ∀ e ∈ es, e.owned small) :
    Allowed sc (es.map row) := by
  intro r hr op hop
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have hit := List.mem_map_of_mem (f := Observation.event) hop
  rw [row_event] at hit
  have h := own e he _ hit
  exact ⟨fun p hp => inc.protectedAt p (h.1 p hp),fun p hp => inc.exclusiveAt p (h.2.1 p hp),
    h.2.2⟩

#print axioms wrapper_shift
#print axioms execution_shift
#print axioms wrapper_perm
#print axioms exec_perm
#print axioms exec_reads
#print axioms row_event
#print axioms allowed

end Crypto.Kzg.VerifyKzgProof.RISCV64.Point
