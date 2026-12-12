import Proofs.Ed25519Sign.RISCV64Arithmetic

namespace Crypto.Ed25519.Sign.RISCV64.ScalarAddition

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_inside)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.ScalarAdd.RISCV64 (instructions)
open Crypto.Ed25519.ScalarAdd.RISCV64.Standard
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
open Arithmetic (pool Pool regionRead regionWrite)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev sumBase (base : Addr) := base + 2416#64
abbrev suffixRegion (root : CPU) : Region := regionSlice (signatureRegion root) 32 32

structure ABI (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = sumBase base
  stack : s.reg 2#5 = root.reg 2#5 - 592#64
  left : s.reg 10#5 = frameBase root + 1616#64
  right : s.reg 11#5 = frameBase root + 1488#64
  modulus : s.reg 12#5 = (pool base).base
  output : s.reg 13#5 = root.reg 12#5 + 32#64
  returns : s.reg 1#5 = base + 200#64

theorem childABI {base root before s}
    (cursor : Cursor base root before (stageStart .scalarAdd))
    (call : ChildEntry .scalarAdd base before s) : ABI base root s := by
  have a := congrArg Prod.fst call.args
  have b := congrArg (fun x => x.2.1) call.args
  have c := congrArg (fun x => x.2.2.1) call.args
  have d := congrArg (fun x => x.2.2.2) call.args
  refine ⟨call.pc, call.stack.trans cursor.stack, ?_, ?_, ?_, ?_, call.link⟩
  · have arg : s.reg 10 = s.reg 10#5 := rfl
    simp only [arguments, stageArguments, arg, frameBase, cursor.stack,
      show before.reg 2 = before.reg 2#5 from rfl] at a ⊢
    rw [a]
    bv_omega
  · have arg : s.reg 11 = s.reg 11#5 := rfl
    simp only [arguments, stageArguments, arg, frameBase, cursor.stack,
      show before.reg 2 = before.reg 2#5 from rfl] at b ⊢
    rw [b]
    bv_omega
  · have arg : s.reg 12 = s.reg 12#5 := rfl
    simpa only [arguments, stageArguments, arg, pool, cursor.modulus,
      show before.reg 18 = before.reg 18#5 from rfl] using c
  · have arg : s.reg 13 = s.reg 13#5 := rfl
    simpa only [arguments, stageArguments, arg, cursor.signature, show before.reg 9 = before.reg 9#5 from rfl] using d

structure Geometry (base : Addr) (root s : CPU) : Prop where
  left : leftRegion s = regionSlice (rootFrame root) 1616 32
  right : rightRegion s = regionSlice (rootFrame root) 1488 32
  modulus : modulusRegion 136 s = pool base
  output : resultRegion s = suffixRegion root

theorem geometry {base root s} (abi : ABI base root s) : Geometry base root s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold leftRegion
    rw [abi.left]
    rfl
  · unfold rightRegion
    rw [abi.right]
    rfl
  · unfold modulusRegion
    rw [abi.modulus]
  · unfold resultRegion
    rw [abi.output]
    rfl

theorem Geometry.signatureContains {base root s p} (g : Geometry base root s)
    (ram : RAMWindow (root.reg 12#5) 64) (hit : (resultRegion s).Contains p) :
    (signatureRegion root).Contains p := by
  rw [g.output] at hit
  exact regionSlice_inside (signatureRegion root) 32 32 ram.noWrap
    (by change 32 + 32 ≤ 64; decide) p hit

structure Input (base : Addr) (root : CPU) (scope : BorrowScope) where
  text : CallerText instructions (sumBase base) (byteLength instructions + 2) root
  textShared : ∀ p, (codeRegion (sumBase base)).Contains p → scope.shared p
  poolData : Pool base root
  poolShared : ∀ p, (pool base).Contains p → scope.shared p

theorem contained {base root scope s} (input : Input base root scope) (layout : RootLayout base root scope)
    (abi : ABI base root s) : Contained (scopeAt 136 (sumBase base) s) scope := by
  have g := geometry abi
  have writes (p : Addr) (h : (scopeAt 136 (sumBase base) s).exclusive p) : scope.exclusive p :=
    layout.wrapper.signatureOwned p (g.signatureContains layout.wrapper.signature.ram h)
  refine ⟨?_, writes⟩
  intro p h
  rcases h with (h | h | h | h) | h
  · exact .inl (input.textShared p h)
  · exact .inr (layout.expand.inside (by decide : 1616 + 32 ≤ 1952) (g.left ▸ h))
  · exact .inr (layout.expand.inside (by decide : 1488 + 32 ≤ 1952) (g.right ▸ h))
  · exact .inl (input.poolShared p (g.modulus ▸ h))
  · exact .inr (writes p h)

def Input.admit {base root scope} {entry : Entry base root scope} {env tick events m s}
    (input : Input base root scope) (pre : Progress entry env tick events m s) (abi : ABI base root s)
    (leftBound : (readLimbs s.mem (frameBase root + 1616#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (rightBound : (readLimbs s.mem (frameBase root + 1488#64)).value < Crypto.Ed25519.ScalarAdd.order) :
    Invocation 136 (sumBase base) := by
  have g := geometry abi
  let localInput := entry.layout.advance pre.ran pre.owned
  let frame := localInput.stack
  let data := input.poolData.advance pre input.poolShared
  have apart := entry.layout.expand.separate
  let text := advanceText pre.ran pre.owned apart input.text input.textShared
  let left := frame.slice 1616 32 (by decide) (by decide) (by decide)
  let right := frame.slice 1488 32 (by decide) (by decide) (by decide)
  let out := localInput.signature.slice 32 32 (by decide) (by decide) (by decide)
  have modAligned : (pool base).base.toNat % 8 = 0 :=
    Crypto.Poly1305.RISCV64.aligned_add _ _ entry.layout.expand.baseAligned (by decide : (6216#64 : Addr).toNat % 8 = 0)
  have outAlign : (s.reg 13#5).toNat % 8 = 0 := by rw [abi.output]; exact out.aligned
  refine ⟨s, abi.pc, text.loaded, evenAddress base entry.layout.expand.baseAligned 2416 (by decide),
    Arithmetic.stackAligned entry.layout abi.stack, ?_, outAlign, ?_, ?_, ?_, text.ram.noWrap,
    g.output.symm ▸ out.ram.noWrap, ?_, ?_, ?_, ?_, (by decide), ?_, ?_, ?_, text.exec, ?_, ?_, ?_⟩
  · rw [abi.returns]
    exact evenAddress base entry.layout.expand.baseAligned 200 (by decide)
  · rw [abi.left]
    exact left.aligned
  · rw [abi.right]
    exact right.aligned
  · rw [abi.modulus]
    exact modAligned
  · intro p h
    exact entry.layout.signatureApart p ⟨g.signatureContains entry.layout.wrapper.signature.ram h.1,
      regionSlice_inside (rootFrame root) 1616 32 frame.ram.noWrap (by decide : 1616 + 32 ≤ 1952) p (g.left ▸ h.2)⟩
  · intro p h
    exact entry.layout.signatureApart p ⟨g.signatureContains entry.layout.wrapper.signature.ram h.1,
      regionSlice_inside (rootFrame root) 1488 32 frame.ram.noWrap (by decide : 1488 + 32 ≤ 1952) p (g.right ▸ h.2)⟩
  · intro p h
    exact apart p (input.textShared p h.2) ((contained input entry.layout abi).2 p h.1)
  · intro p h
    exact apart p (input.poolShared p (g.modulus ▸ h.2)) ((contained input entry.layout abi).2 p h.1)
  · rw [g.left]
    exact ⟨left.ram.noWrap, fun _ h => regionRead (r := regionSlice (rootFrame root) 1616 32) left h⟩
  · rw [g.right]
    exact ⟨right.ram.noWrap, fun _ h => regionRead (r := regionSlice (rootFrame root) 1488 32) right h⟩
  · rw [g.modulus]
    exact ⟨data.ram.noWrap, data.read⟩
  · intro p h
    exact regionWrite (r := suffixRegion root) out (g.output ▸ h)
  · change (readLimbs s.mem (s.reg 10#5)).value < (readLimbs s.mem (s.reg 12#5)).value
    rwa [abi.left, abi.modulus, data.order]
  · change (readLimbs s.mem (s.reg 11#5)).value < (readLimbs s.mem (s.reg 12#5)).value
    rwa [abi.right, abi.modulus, data.order]

#print axioms Input.admit
end Crypto.Ed25519.Sign.RISCV64.ScalarAddition
