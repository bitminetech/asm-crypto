import Proofs.BlsAggregate.X86Serial

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)


open Crypto.BlsG2Add.X86_64 (CanRead CanWrite)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Access (o : Cpu) (a : Authority) : Prop where
  placed : Placed o
  live : o.ms = none
  aligned : (o.regs.get .rsp).toNat % 16 = 8
  code : loaded instructions o.rip o
  valid : (Region.mk o.rip (byteLength instructions)).Valid
  auth : CodeAuthority instructions o.rip a
  target : ∀ c : Child, canonical (c.receiver o.rip) = true
  stackRead : CanRead (layoutAt o).area a
  stackWrite : CanWrite (layoutAt o).area a
  inputRead : CanRead (header o).region a
  outputRead : CanRead (output o) a
  outputWrite : CanWrite (output o) a
  literalRead : CanRead (oneLiteral o.rip) a
  pool : literal (byteView o.mem) (oneLiteral o.rip).base
  linkValid : (linkArea o).Valid
  linkRead : CanRead (linkArea o) a
  linkStack : (linkArea o).Disjoint (layoutAt o).area
  linkOut : (linkArea o).Disjoint (output o)
  returnPC : canonical (o.mem.readSize .q (o.regs.get .rsp)) = true

variable {o s : Cpu} {a : Authority}

theorem Access.stack (v : Access o a) : 2456 ≤ ((layoutAt o).low - 8#64).toNat ∧
    ((layoutAt o).low - 8#64).toNat % 16 = 8 := by
  have room : 3384 ≤ (o.regs.get .rsp).toNat := v.placed.good.room
  have align := v.aligned
  change 2456 ≤ (o.regs.get .rsp - 920#64 - 8#64).toNat ∧
    (o.regs.get .rsp - 920#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub,show 920#64 + 8#64 = 928#64 from rfl,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 928 ≤ _;omega)]
  change 2456 ≤ (o.regs.get .rsp).toNat - 928 ∧ ((o.regs.get .rsp).toNat - 928) % 16 = 8
  omega

theorem Access.low (v : Access o a) : (layoutAt o).low.toNat % 8 = 0 := by
  have room : 3384 ≤ (o.regs.get .rsp).toNat := v.placed.good.room
  have align := v.aligned
  change (o.regs.get .rsp - 920#64).toNat % 8 = 0
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 920 ≤ _;omega)]
  change ((o.regs.get .rsp).toNat - 920) % 8 = 0
  omega

theorem Access.buffer (a : Access o a) (side : Bool) : ((layoutAt o).address side).toNat % 8 = 0 := by
  cases side
  · exact a.low
  · change ((layoutAt o).low + 576#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,a.low]
    decide

theorem Access.point (a : Access o a) : (layoutAt o).point.base.toNat % 8 = 0 := by
  rw [Stack.point_eq]
  change ((layoutAt o).low + 288#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,a.low]
  decide

theorem Access.pointValid (a : Access o a) : (layoutAt o).point.Valid :=
  a.placed.good.extent _ _ (by change 2464 + 288 + 288 ≤ 3384;decide)

theorem Access.inside (a : Access o a) (p : Val) (hit : (layoutAt o).workspace.Contains p) :
    (layoutAt o).area.Contains p := a.placed.good.inside _ _ a.placed.good.workspace_fits p hit


theorem Access.unchanged (v : Access o a) (stable : Preserves (layoutAt o) (savedMemory o) (byteView s.mem))
    (p : Val) (away : ¬(layoutAt o).area.Contains p) : s.mem.read p = o.mem.read p := by
  have eq := (stable.outside v.placed.good p away).trans ((saved_frame o v.placed.good).outside v.placed.good p away)
  simpa [byteView,Arm64.Memory.ofFn] using eq

def childFrame (o : Cpu) (n : Nat) := stackRegion ((layoutAt o).low - 8#64) n
def childLink (o : Cpu) : Region := ⟨(layoutAt o).low - 8#64,8⟩

theorem childFrame_eq (o : Cpu) (n : Nat) (fit : n ≤ 2456) :
    childFrame o n = (layoutAt o).part (2456-n) n := by
  unfold childFrame Stack.part Stack.area
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by change 2456-n ≤ 3384;omega)]
  change stackRegion (o.regs.get .rsp - 920#64 - 8#64) n =
    Region.mk (o.regs.get .rsp - BitVec.ofNat 64 (3384-(2456-n))) n
  rw [show 3384-(2456-n) = 928+n by omega]
  unfold stackRegion
  rw [BitVec.ofNat_add,BitVec.sub_sub,BitVec.sub_sub,← BitVec.add_assoc]
  rfl

theorem childLink_eq (o : Cpu) : childLink o = (layoutAt o).part 2456 8 := by
  unfold childLink Stack.part Stack.area Crypto.HMACSHA256.regionSlice stackRegion
  congr 1
  change o.regs.get .rsp - 920#64 - 8#64 = o.regs.get .rsp - 3384#64 + 2456#64
  bv_omega

theorem Access.frameValid (v : Access o a) {n} (fit : n ≤ 2456) :
    (childFrame o n).Valid := by
  rw [childFrame_eq _ _ fit];exact v.placed.good.extent _ _ (by change 2456-n+n ≤ 3384;omega)

theorem Access.frameLink (v : Access o a) {n} (fit : n ≤ 2456) :
    (childFrame o n).Disjoint (childLink o) := by
  rw [childFrame_eq _ _ fit,childLink_eq]
  exact v.placed.good.separate _ _ _ _ (by omega) (by change 2456+8 ≤ 3384;decide)

theorem Access.linkValidChild (v : Access o a) : (childLink o).Valid := by
  rw [childLink_eq];exact v.placed.good.extent _ _ (by change 2456+8 ≤ 3384;decide)

theorem Access.linkInside (v : Access o a) : ∀ p, (childLink o).Contains p → (layoutAt o).callee.Contains p := by
  rw [childLink_eq];exact v.placed.good.subset 2456 8 0 2464 (by decide) (by decide) (by change 2464 ≤ 3384;decide)

theorem Access.apart (v : Access o a) : (layoutAt o).callee.Disjoint (layoutAt o).workspace :=
  v.placed.good.separate 0 2464 2464 872 (by decide) (by change 2464+872 ≤ 3384;decide)

#print axioms Access.stack
#print axioms Access.low
#print axioms Access.buffer
#print axioms Access.point
#print axioms Access.pointValid
#print axioms Access.inside
#print axioms Access.unchanged
#print axioms childFrame_eq
#print axioms childLink_eq
#print axioms Access.frameValid
#print axioms Access.frameLink
#print axioms Access.linkValidChild
#print axioms Access.linkInside
#print axioms Access.apart

end Crypto.BlsAggregate.X86_64
