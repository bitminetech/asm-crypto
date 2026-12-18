import Proofs.BlsAggregate.ARMAdd
import Proofs.BlsAggregate.ARMResources

set_option maxRecDepth 22000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

/-- Memory grants consumed by the wrapper itself and inherited by its callees. -/
structure Access (s : State) : Prop where
  placed : Placed s
  live : s.status = .Running
  code : (wrapper s.pc).CodeLoaded s.mem
  aligned : s.spAligned = true
  stackRead : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  inputRead : ∀ p, (header s).region.Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  poolRead : ∀ p, (oneLiteral s.pc).Contains p → s.mem.canRead p 1 = true
  one : literal s.mem (oneLiteral s.pc).base

variable {o s : State}

theorem Access.stack (a : Access o) (eq : s.sp = (layoutAt o).low) :
    s.spAligned = true := by
  apply beq_iff_eq.mpr
  rw [eq]
  exact BlsG1Double.ARM64.aligned_sub _ 960#64 (beq_iff_eq.mp a.aligned) (by decide)

theorem Access.low (a : Access o) : (layoutAt o).low.toNat % 8 = 0 := by
  have alignment := congrArg BitVec.toNat
    (BlsG1Double.ARM64.aligned_sub _ 960#64 (beq_iff_eq.mp a.aligned) (by decide))
  change ((layoutAt o).low.toNat &&& (2^4 - 1)) = 0 at alignment
  rw [Nat.and_two_pow_sub_one_eq_mod] at alignment
  omega

theorem Access.buffer (a : Access o) (side : Bool) : ((layoutAt o).address side).toNat % 8 = 0 := by
  cases side
  · exact a.low
  · change ((layoutAt o).low + 576#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,a.low]
    decide

theorem Access.point (a : Access o) : (layoutAt o).point.base.toNat % 8 = 0 := by
  rw [Stack.point_eq]
  change ((layoutAt o).low + 288#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,a.low]
  decide

theorem Access.pointValid (a : Access o) : (layoutAt o).point.Valid :=
  a.placed.good.extent _ _ (by change 2592 + 288 + 288 ≤ 3552;decide)

theorem Access.inside (a : Access o) (p : Address) (hit : (layoutAt o).workspace.Contains p) :
    (layoutAt o).area.Contains p := a.placed.good.inside _ _ a.placed.good.workspace_fits p hit

theorem Access.unchanged (a : Access o) (stable : Preserves (layoutAt o) (savedMemory o) s.mem)
    (p : Address) (away : ¬(layoutAt o).area.Contains p) : s.mem.cells p = o.mem.cells p :=
  (stable.outside a.placed.good p away).trans ((saved_frame o a.placed.good).outside a.placed.good p away)

theorem Reached.read (r : Reached o s) {p : Address} (read : o.mem.canRead p 1 = true) :
    s.mem.canRead p 1 = true := by
  obtain ⟨_,path⟩ := r
  exact keeps_read path _ _ read

theorem Reached.write (r : Reached o s) {p : Address} (write : o.mem.canWrite p 1 = true) :
    s.mem.canWrite p 1 = true := by
  obtain ⟨_,path⟩ := r
  exact keeps_write path _ _ write

#print axioms Access.stack
#print axioms Access.low
#print axioms Access.buffer
#print axioms Access.point
#print axioms Access.pointValid
#print axioms Access.inside
#print axioms Access.unchanged
#print axioms Reached.read
#print axioms Reached.write

end Crypto.BlsAggregate.ARM64
