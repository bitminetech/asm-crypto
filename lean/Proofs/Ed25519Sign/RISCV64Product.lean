import Proofs.Ed25519Sign.RISCV64Arithmetic

namespace Crypto.Ed25519.Sign.RISCV64.ScalarMultiply

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_inside)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.ScalarMul.RISCV64 (reordered reorder_effect)
open Crypto.Ed25519.ScalarMul.RISCV64.Standard (Invocation codeRegion modulusRegion)
open Crypto.Ed25519.ScalarMulImage.RISCV64 (instructions)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (Footprints stackRegion resultRegion leftRegion rightRegion constantRegion savedStack)
open Crypto.Keccak256 (byteLength)
open Arithmetic (pool Pool regionRead regionWrite)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

inductive Slot where
  | challenge | unscale

def Slot.stage : Slot → Stage
  | .challenge => .challengeMultiply
  | .unscale => .unscale

def Slot.left : Slot → Nat
  | .challenge => 1360
  | .unscale => 1680

def Slot.output : Slot → Nat
  | .challenge => 1680
  | .unscale => 1488

def rightArea (slot : Slot) (base : Addr) (root : CPU) : Region :=
  match slot with
  | .challenge => regionSlice (rootFrame root) 1648 32
  | .unscale => regionSlice (pool base) 72 32

abbrev productBase (base : Addr) := base + 1248#64
abbrev scopeAt := Crypto.Ed25519.ScalarMul.RISCV64.Standard.scope

structure ABI (slot : Slot) (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = productBase base
  stack : s.reg 2#5 = root.reg 2#5 - 592#64
  left : s.reg 10#5 = frameBase root + BitVec.ofNat 64 slot.left
  right : s.reg 11#5 = (rightArea slot base root).base
  modulus : s.reg 12#5 = (pool base).base
  output : s.reg 13#5 = frameBase root + BitVec.ofNat 64 slot.output
  returns : s.reg 1#5 = base + BitVec.ofNat 64 (stageSite slot.stage + 4)

theorem childABI {slot base root before s}
    (cursor : Cursor base root before (stageStart slot.stage))
    (call : ChildEntry slot.stage base before s) : ABI slot base root s := by
  have a := congrArg Prod.fst call.args
  have b := congrArg (fun x => x.2.1) call.args
  have c := congrArg (fun x => x.2.2.1) call.args
  have d := congrArg (fun x => x.2.2.2) call.args
  refine ⟨?_, call.stack.trans cursor.stack, ?_, ?_, ?_, ?_, call.link⟩
  · cases slot <;> exact call.pc
  · have arg : s.reg 10 = s.reg 10#5 := rfl
    cases slot <;> simp only [arguments, Slot.stage, stageArguments, Slot.left, arg, frameBase, cursor.stack,
      show before.reg 2 = before.reg 2#5 from rfl] at a ⊢ <;> rw [a] <;> bv_omega
  · have arg : s.reg 11 = s.reg 11#5 := rfl
    cases slot <;> simp only [arguments, Slot.stage, stageArguments, rightArea, regionSlice, arg,
      rootFrame, frameBase, pool, cursor.stack, cursor.modulus,
      show before.reg 2 = before.reg 2#5 from rfl, show before.reg 18 = before.reg 18#5 from rfl] at b ⊢
    all_goals rw [b] <;> bv_omega
  · have arg : s.reg 12 = s.reg 12#5 := rfl
    cases slot <;> simpa only [arguments, Slot.stage, stageArguments, arg, pool, cursor.modulus,
      show before.reg 18 = before.reg 18#5 from rfl] using c
  · have arg : s.reg 13 = s.reg 13#5 := rfl
    cases slot <;> simp only [arguments, Slot.stage, stageArguments, Slot.output, arg, frameBase, cursor.stack,
      show before.reg 2 = before.reg 2#5 from rfl] at d ⊢ <;> rw [d] <;> bv_omega

structure Geometry (slot : Slot) (base : Addr) (root s : CPU) : Prop where
  scratch : stackRegion (reordered s) = regionSlice (rootFrame root) 1328 32
  left : leftRegion (reordered s) = regionSlice (rootFrame root) slot.left 32
  right : rightRegion (reordered s) = rightArea slot base root
  modulus : modulusRegion s = pool base
  constants : constantRegion (reordered s) = regionSlice (pool base) 0 40
  output : resultRegion (reordered s) = regionSlice (rootFrame root) slot.output 32

theorem geometry {slot base root s} (abi : ABI slot base root s) : Geometry slot base root s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have r : (reordered s).reg 2 = s.reg 2#5 := by rw [reorder_effect]; rfl
    unfold stackRegion savedStack
    rw [r, abi.stack]
    congr 1
    change root.reg 2#5 - 592#64 - 32#64 = root.reg 2#5 - 1952#64 + 1328#64
    bv_omega
  · have r : (reordered s).reg 11 = s.reg 10#5 := by rw [reorder_effect]; rfl
    unfold leftRegion
    rw [r, abi.left]
    rfl
  · have r : (reordered s).reg 12 = s.reg 11#5 := by rw [reorder_effect]; rfl
    unfold rightRegion
    rw [r, abi.right]
    cases slot <;> rfl
  · have r : (reordered s).reg 13 = s.reg 12#5 := by rw [reorder_effect]; rfl
    unfold modulusRegion constantRegion
    rw [r, abi.modulus]
    rfl
  · have r : (reordered s).reg 13 = s.reg 12#5 := by rw [reorder_effect]; rfl
    unfold constantRegion
    rw [r, abi.modulus]
    simp [pool, regionSlice]
  · have r : (reordered s).reg 10 = s.reg 13#5 := by rw [reorder_effect]; rfl
    unfold resultRegion
    rw [r, abi.output]
    rfl

structure Input (base : Addr) (root : CPU) (scope : BorrowScope) where
  text : CallerText instructions (productBase base) (byteLength instructions + 2) root
  textShared : ∀ p, (codeRegion (productBase base)).Contains p → scope.shared p
  poolData : Pool base root
  poolShared : ∀ p, (pool base).Contains p → scope.shared p

def rightRAM {slot base root scope} (input : Input base root scope) (layout : RootLayout base root scope) :
    RAMWindow (rightArea slot base root).base 32 := by
  cases slot
  · exact layout.expand.stack.offset (k := 1648) (by decide) (by decide)
  · exact input.poolData.ram.offset (k := 72) (by decide) (by decide)

theorem contained {slot base root scope s} (input : Input base root scope) (layout : RootLayout base root scope)
    (abi : ABI slot base root s) : Contained (scopeAt (productBase base) s) scope := by
  have g := geometry abi
  have writes (p : Addr) (h : (scopeAt (productBase base) s).exclusive p) : scope.exclusive p := by
    rcases h with h | h
    · exact layout.expand.inside (by cases slot <;> decide : slot.output + 32 ≤ 1952) (g.output ▸ h)
    · exact layout.expand.inside (by decide : 1328 + 32 ≤ 1952) (g.scratch ▸ h)
  refine ⟨?_, writes⟩
  intro p h
  rcases h with (h | h | h | h) | h
  · exact .inl (input.textShared p h)
  · exact .inr (layout.expand.inside (by cases slot <;> decide : slot.left + 32 ≤ 1952) (g.left ▸ h))
  · have atRight := g.right ▸ h
    cases slot
    · exact .inr (layout.expand.inside (by decide : 1648 + 32 ≤ 1952) atRight)
    · exact .inl (input.poolShared p (regionSlice_inside _ _ _ input.poolData.ram.noWrap
        (by decide : 72 + 32 ≤ 136) p atRight))
  · exact .inl (input.poolShared p (g.modulus ▸ h))
  · exact .inr (writes p h)

def Input.admit {base root scope} {entry : Entry base root scope} {env tick events m s slot}
    (input : Input base root scope) (pre : Progress entry env tick events m s)
    (abi : ABI slot base root s) (bound : slot = .challenge →
      (readLimbs s.mem (rightArea slot base root).base).value < Crypto.Ed25519.ScalarAdd.order) :
    Invocation (productBase base) := by
  have g := geometry abi
  let frame := (entry.layout.advance pre.ran pre.owned).stack
  let data := input.poolData.advance pre input.poolShared
  have apart := entry.layout.expand.separate
  let text := advanceText pre.ran pre.owned apart input.text input.textShared
  let scratch := frame.slice 1328 32 (by decide) (by decide) (by decide)
  let left := frame.slice slot.left 32 (by cases slot <;> decide) (by cases slot <;> decide) (by decide)
  let out := frame.slice slot.output 32 (by cases slot <;> decide) (by cases slot <;> decide) (by decide)
  have rightRegionByte (p : Addr) (hit : (rightArea slot base root).Contains p) : s.mem.canRead p 1 = true := by
    cases slot
    · exact regionRead (r := rightArea .challenge base root)
        (frame.slice 1648 32 (by decide) (by decide) (by decide)) hit
    · exact data.read p (regionSlice_inside _ _ _ data.ram.noWrap (by decide : 72 + 32 ≤ 136) p hit)
  have separation (p : Addr) (out : (scopeAt (productBase base) s).exclusive p)
      (read : (scopeAt (productBase base) s).shared p) : False := by
    have exclusive := (contained input entry.layout abi).2 p out
    have notNear (off len : Nat) (fit : off + len ≤ 1952) (fitLeft : slot.left + 32 ≤ 1952)
        (order : off + len ≤ slot.left ∨ slot.left + 32 ≤ off)
        (rightOrder : off + len ≤ 1648 ∨ 1648 + 32 ≤ off)
        (here : (regionSlice (rootFrame root) off len).Contains p) : False := by
      rcases read with text | l | r | mod
      · exact apart p (input.textShared p text) exclusive
      · exact FrameBytes.apart entry.layout off len slot.left 32 fit fitLeft order here (g.left ▸ l)
      · have rightHit := g.right ▸ r
        cases slot
        · exact FrameBytes.apart entry.layout off len 1648 32 fit (by decide) rightOrder here rightHit
        · exact apart p (input.poolShared p (regionSlice_inside _ _ _ data.ram.noWrap
            (by decide : 72 + 32 ≤ 136) p rightHit)) exclusive
      · exact apart p (input.poolShared p (g.modulus ▸ mod)) exclusive
    rcases out with h | h
    · exact notNear slot.output 32 (by cases slot <;> decide) (by cases slot <;> decide)
        (by cases slot <;> decide) (by cases slot <;> decide) (g.output ▸ h)
    · exact notNear 1328 32 (by decide) (by cases slot <;> decide)
        (by cases slot <;> decide) (by decide) (g.scratch ▸ h)
  have rMod : (reordered s).reg 13 = (pool base).base := by rw [reorder_effect]; exact abi.modulus
  have rRight : (reordered s).reg 12 = (rightArea slot base root).base := by rw [reorder_effect]; exact abi.right
  have poolAligned : (pool base).base.toNat % 8 = 0 :=
    Crypto.Poly1305.RISCV64.aligned_add _ _ entry.layout.expand.baseAligned (by decide : (6216#64 : Addr).toNat % 8 = 0)
  have regions : Footprints (reordered s) := by
    refine ⟨g.scratch.symm ▸ scratch.ram.noWrap, g.output.symm ▸ out.ram.noWrap,
      g.left.symm ▸ left.ram.noWrap, g.right.symm ▸ (by cases slot <;> exact (rightRAM input entry.layout).noWrap),
      g.constants.symm ▸ Crypto.HMACSHA256.regionSlice_valid (pool base) 0 40 data.ram.noWrap (by change 40 ≤ 136; decide), ?_, ?_, ?_, ?_⟩
    · rw [g.scratch, g.output]
      exact regionSlices_disjoint (rootFrame root) 1328 32 slot.output 32 frame.ram.noWrap
        (by cases slot <;> decide) (by change _ ≤ 1952; cases slot <;> decide)
    · rw [g.scratch, g.left]
      exact regionSlices_disjoint (rootFrame root) 1328 32 slot.left 32 frame.ram.noWrap
        (by cases slot <;> decide) (by change _ ≤ 1952; cases slot <;> decide)
    · intro p both
      exact separation p (.inr both.1) (.inr (.inr (.inl both.2)))
    · intro p both
      exact separation p (.inr both.1) (.inr (.inr (.inr (g.modulus.symm ▸
        regionSlice_inside (pool base) 0 40 data.ram.noWrap (by change 40 ≤ 136; decide) p (g.constants ▸ both.2)))))
  refine ⟨s, abi.pc, text.loaded, text.ram.noWrap, evenAddress base entry.layout.expand.baseAligned 1248 (by decide),
    text.exec, regions, separation, Arithmetic.stackAligned entry.layout abi.stack, ?_,
    g.left.symm ▸ left.aligned, ?_, g.output.symm ▸ out.aligned, ?_,
    (fun p h => regionRead (r := regionSlice (rootFrame root) slot.left 32) left (g.left ▸ h)),
    (fun p h => rightRegionByte p (g.right ▸ h)), g.modulus.symm ▸ data.ram.noWrap,
    (fun p h => data.read p (g.modulus ▸ h)),
    (fun p h => regionWrite (r := regionSlice (rootFrame root) slot.output 32) out (g.output ▸ h)),
    (fun p h => regionRead (r := regionSlice (rootFrame root) 1328 32) scratch (g.scratch ▸ h)),
    (fun p h => regionWrite (r := regionSlice (rootFrame root) 1328 32) scratch (g.scratch ▸ h)), ?_, ?_⟩
  · change (s.reg 1#5).toNat % 2 = 0
    rw [abi.returns]
    exact evenAddress base entry.layout.expand.baseAligned _ (by cases slot <;> decide)
  · rw [g.right]
    cases slot
    · exact (frame.slice 1648 32 (by decide) (by decide) (by decide)).aligned
    · exact Crypto.Poly1305.RISCV64.aligned_add _ _ poolAligned (by decide : (72#64 : Addr).toNat % 8 = 0)
  · rw [g.constants]
    change (((pool base).base + 0#64).toNat % 8 = 0)
    rwa [BitVec.add_zero]
  · rw [rMod]
    exact data.montgomery
  · rw [rRight, rMod, data.order]
    cases slot
    · exact bound rfl
    · change (readLimbs s.mem ((pool base).base + 72#64)).value < _
      rw [data.r2]
      exact Nat.mod_lt _ (by decide)

#print axioms Input.admit
end Crypto.Ed25519.Sign.RISCV64.ScalarMultiply
