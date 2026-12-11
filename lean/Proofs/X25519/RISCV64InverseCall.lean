import Proofs.X25519.RISCV64Loop
import Proofs.X25519Invert.RISCV64Native

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.X25519.Invert (RepresentsInverse)
open Crypto.X25519.Invert.RISCV64
  (CodeRights LinkedCodeLoaded TableLoaded EntryRegions LinkedReplay boundary boundaryEvents
    fullStack inputRegion resultRegion inputWords outputWords NativeResult)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

def inverseSite : Fin 24 := 22

def inverseBase (base : Addr) := base + BitVec.ofNat 64 (routineOffset .invert)

def inverseArea (sp : Addr) : Region := ⟨sp - 240#64, 752⟩

structure InverseArea (s : CPU) : Prop where
  available : 240 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  valid : (inverseArea (s.reg 2)).Valid
  read : ∀ p, (inverseArea (s.reg 2)).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (inverseArea (s.reg 2)).Contains p → s.mem.canWrite p 1 = true

theorem entry_regions {base : Addr} {s : CPU} (call : CallEffect base inverseSite s)
    (area : InverseArea s) : EntryRegions (called inverseSite s) := by
  let whole := inverseArea (s.reg 2)
  let entered := called inverseSite s
  have arg0 : entered.reg 11 = s.reg 2 + 480#64 := call.arguments 1 .temp (by rfl)
  have arg1 : entered.reg 10 = s.reg 2 + 96#64 := call.arguments 0 .z2 (by rfl)
  have stack : fullStack entered = regionSlice whole 0 240 := by
    unfold fullStack Crypto.HMACSHA256.stackRegion regionSlice whole inverseArea
    change (⟨entered.reg 2 - 240#64, 240⟩ : Region) = ⟨s.reg 2 - 240#64 + 0#64, 240⟩
    rw [show entered.reg 2 = s.reg 2 from call.stack, BitVec.add_zero]
  have lhs : inputRegion entered = regionSlice whole 336 32 := by
    unfold inputRegion
    rw [show entered.reg 10#5 = _ from arg1]
    unfold whole inverseArea regionSlice
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have rhs : resultRegion entered = regionSlice whole 720 32 := by
    unfold resultRegion
    rw [show entered.reg 11#5 = _ from arg0]
    unfold whole inverseArea regionSlice
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have inside {off width : Nat} (fit : off + width ≤ 752) (p : Addr)
      (hit : (regionSlice whole off width).Contains p) : whole.Contains p :=
    regionSlice_inside whole off width area.valid fit p hit
  have readable (p : Addr) (h : whole.Contains p) : entered.mem.canRead p 1 = true := by
    rw [show entered.mem = s.mem from call.memory]
    exact area.read p h
  have writable (p : Addr) (h : whole.Contains p) : entered.mem.canWrite p 1 = true := by
    rw [show entered.mem = s.mem from call.memory]
    exact area.write p h
  change EntryRegions entered
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show entered.reg 2#5 = s.reg 2 from call.stack]
    exact area.available
  · rw [show entered.reg 2#5 = s.reg 2 from call.stack]
    exact area.aligned
  · rw [lhs]
    exact regionSlice_valid _ _ _ area.valid (by change 368 ≤ 752; decide)
  · rw [rhs]
    exact regionSlice_valid _ _ _ area.valid (by change 752 ≤ 752; decide)
  · rw [show entered.reg 10#5 = _ from arg1, BitVec.toNat_add]
    change ((s.reg 2).toNat + 96) % (2 ^ 64) % 8 = 0
    have h := area.aligned
    omega
  · rw [show entered.reg 11#5 = _ from arg0, BitVec.toNat_add]
    change ((s.reg 2).toNat + 480) % (2 ^ 64) % 8 = 0
    have h := area.aligned
    omega
  · rw [stack, lhs]
    exact regionSlices_disjoint _ _ _ _ _ area.valid (by decide) (by change 368 ≤ 752; decide)
  · rw [stack, rhs]
    exact regionSlices_disjoint _ _ _ _ _ area.valid (by decide) (by change 752 ≤ 752; decide)
  · rw [lhs, rhs]
    exact regionSlices_disjoint _ _ _ _ _ area.valid (by change 368 ≤ 720; decide) (by change 752 ≤ 752; decide)
  · rw [stack]
    exact fun p h => readable p (inside (by decide) p h)
  · rw [stack]
    exact fun p h => writable p (inside (by decide) p h)
  · rw [lhs]
    exact fun p h => readable p (inside (by decide) p h)
  · rw [rhs]
    exact fun p h => writable p (inside (by decide) p h)

structure InverseCall (base : Addr) (s out : CPU) : Prop where
  path : LinkedReplay (inverseBase base) (called inverseSite s) (boundaryEvents (called inverseSite s)) out
  native : NativeResult (called inverseSite s) out
  value : RepresentsInverse (fieldImage s .z2) (fieldImage out .temp)
  pc : out.pc = base + 436#64
  stack : out.reg 2 = s.reg 2

set_option maxHeartbeats 2000000 in
theorem inverse_call {base : Addr} {s : CPU} (atSite : s.pc = base + 428#64)
    (alignment : base.toNat % 8 = 0) (area : InverseArea s)
    (images : LinkedCodeLoaded (inverseBase base) s.mem)
    (rights : CodeRights (inverseBase base) (called inverseSite s))
    (table : TableLoaded (inverseBase base) s.mem) :
    InverseCall base s (boundary (called inverseSite s)) := by
  have place : s.pc = base + BitVec.ofNat 64 (prepareOffset inverseSite) := atSite
  have effect := call_effect base inverseSite s place
  have entry : (called inverseSite s).pc = inverseBase base := effect.target
  have even : base.toNat % 2 = 0 := by omega
  have calleeAlignment : (inverseBase base).toNat % 8 = 0 := by
    unfold inverseBase
    rw [BitVec.toNat_add]
    change (base.toNat + 720) % (2 ^ 64) % 8 = 0
    omega
  have ret : ((called inverseSite s).reg 1#5).toNat % 2 = 0 := by
    rw [show (called inverseSite s).reg 1#5 = _ from effect.link]
    exact even_resume _ even
  obtain ⟨out, path, result, same⟩ := Crypto.X25519.Invert.RISCV64.native_inverts
    (called inverseSite s) entry calleeAlignment (effect.memory ▸ images) rights (effect.memory ▸ table)
    (entry_regions effect area) ret
  subst out
  have sp : (boundary (called inverseSite s)).reg 2 = s.reg 2 := result.stack.trans effect.stack
  have source : (inputWords (called inverseSite s)).bytes = fieldImage s .z2 := by
    change (readWords (called inverseSite s).mem ((called inverseSite s).reg 10)).bytes = _
    rw [effect.memory, show (called inverseSite s).reg 10 = _ from effect.arguments 0 .z2 (by rfl)]
    rfl
  have dest : (outputWords (called inverseSite s) (boundary (called inverseSite s))).bytes =
      fieldImage (boundary (called inverseSite s)) .temp := by
    change (readWords (boundary (called inverseSite s)).mem ((called inverseSite s).reg 11)).bytes = _
    rw [show (called inverseSite s).reg 11 = _ from effect.arguments 1 .temp (by rfl)]
    unfold fieldImage
    rw [sp]
    rfl
  refine ⟨path, result, ?_, ?_, sp⟩
  · rw [← source, ← dest]
    unfold RepresentsInverse
    rw [result.value]
    exact Crypto.X25519.Invert.representative_mod _
  · have pc := result.pc.trans effect.link
    change _ = base + 432#64 + 4#64 at pc
    simpa only [BitVec.add_assoc] using pc

end Crypto.X25519.Ladder.RISCV64
