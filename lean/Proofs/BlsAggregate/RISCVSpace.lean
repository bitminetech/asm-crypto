import Proofs.BlsAggregate.RISCVSerial
import Proofs.BlsAggregate.ChildStack

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.Baseline (Address)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)

structure Rights (s : CPU) : Prop where
  placed : Placed s
  code : TextImage riscvInstructions s.pc s
  aligned : s.pc.toNat % 2 = 0
  alignedStack : (s.reg 2#5).toNat % 16 = 0
  link : (s.reg 1#5).toNat % 2 = 0
  stackRead : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  inputRead : ∀ p, (header s).region.Contains p → s.mem.canRead p 1 = true
  outputRead : ∀ p, (output s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  poolRead : ∀ p, (oneLiteral s.pc).Contains p → s.mem.canRead p 1 = true
  one : literal s.mem (oneLiteral s.pc).base


theorem Rights.stack (a : Rights o) : (layoutAt o).low.toNat % 16 = 0 := by
  have h : 3600 ≤ (o.reg 2#5).toNat := a.placed.good.room
  change (o.reg 2#5 - 976#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (by change 976 ≤ (o.reg 2#5).toNat;omega)]
  change ((o.reg 2#5).toNat - 976) % 16 = 0
  have := a.alignedStack
  omega

theorem Rights.low (a : Rights o) : (layoutAt o).low.toNat % 8 = 0 := by
  have := a.stack
  omega

theorem Rights.buffer (a : Rights o) (side : Bool) : ((layoutAt o).address side).toNat % 8 = 0 := by
  cases side
  · exact a.low
  · change ((layoutAt o).low + 576#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,a.low]
    decide

theorem Rights.point (a : Rights o) : (layoutAt o).point.base.toNat % 8 = 0 := by
  rw [Stack.point_eq]
  change ((layoutAt o).low + 288#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,a.low]
  decide

theorem Rights.pointValid (a : Rights o) : (layoutAt o).point.Valid :=
  a.placed.good.extent _ _ (by change 2624 + 288 + 288 ≤ 3600;decide)

theorem Rights.inside (a : Rights o) (p : Address) (hit : (layoutAt o).workspace.Contains p) :
    (layoutAt o).area.Contains p := a.placed.good.inside _ _ a.placed.good.workspace_fits p hit

theorem Rights.unchanged (a : Rights o) (stable : Preserves (layoutAt o) (savedMemory o) s.mem)
    (p : Address) (away : ¬(layoutAt o).area.Contains p) : s.mem.cells p = o.mem.cells p :=
  (stable.outside a.placed.good p away).trans ((saved_frame o a.placed.good).outside a.placed.good p away)


theorem Rights.child (a : Rights o) {n : Nat} (fit : n ≤ 2624) :
    (stackRegion (layoutAt o).low n).Valid ∧
    (∀ x, (stackRegion (layoutAt o).low n).Contains x → (layoutAt o).area.Contains x) ∧
    (stackRegion (layoutAt o).low n).Disjoint (layoutAt o).workspace := by
  have g := a.placed.good
  have sub := g.localStack n fit
  exact ⟨stackRegion_valid _ _ (Nat.le_trans fit g.child_room),
    fun x h => g.child_inside x (sub x h),fun x h => g.callee_workspace x ⟨sub x h.1,h.2⟩⟩

theorem Reached.read (r : Reached o s) {p : Address} (read : o.mem.canRead p 1 = true) :
    s.mem.canRead p 1 = true := r.keeps_read _ _ read

theorem Reached.write (r : Reached o s) {p : Address} (write : o.mem.canWrite p 1 = true) :
    s.mem.canWrite p 1 = true := r.keeps_write _ _ write

theorem Rights.linkAt (a : Rights o) (n : Nat) (even : n % 2 = 0) :
    (o.pc + BitVec.ofNat 64 n).toNat % 2 = 0 := by
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,a.aligned,
    BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),even]

theorem Rights.childAligned (a : Rights o) (c : Child) : (c.receiver o.pc).toNat % 2 = 0 := by
  rw [Child.receiver,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,a.aligned]
  cases c <;> decide +kernel

#print axioms Rights.stack
#print axioms Rights.low
#print axioms Rights.buffer
#print axioms Rights.point
#print axioms Rights.pointValid
#print axioms Rights.inside
#print axioms Rights.unchanged
#print axioms Rights.child
#print axioms Reached.read
#print axioms Reached.write
#print axioms Rights.linkAt
#print axioms Rights.childAligned

end Crypto.BlsAggregate.RISCV64
