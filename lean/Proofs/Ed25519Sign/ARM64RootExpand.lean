import Proofs.Ed25519Sign.ARM64RootEntry
import Proofs.Ed25519Sign.ARM64SavedArgs
import Proofs.Ed25519Sign.ARM64ScalarValue

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.Ed25519ExpandRFC (reference)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice_inside regionSlices_disjoint stackRegion_slice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)

theorem workingInside {root p : Word} (valid : 1792 ≤ root.toNat)
    (hit : (Expander.writeArea root).Contains p) : (localFrame root).Contains p :=
  regionSlice_inside _ 0 1280 (stackRegion_valid root 1792 valid) (by decide : 0 + 1280 ≤ 1792) p hit

structure Expanded {profile base scope s}
    (c : EntryInput profile base scope s) (out : State) : Prop where
  pc : out.pc = base + 56#64
  live : out.status = .Running
  sp : out.sp = s.sp - 576#64
  args : SavedArgs out (s.readReg64 .x1) (s.readReg64 .x2) (base + 5912#64)
  stack : HashStack s.sp out.mem
  scalar : blockAt out.mem out.sp = (reference c.seed).1
  noncePrefix : blockAt out.mem (out.sp + 32#64) = (reference c.seed).2
  saves : ∀ i : Fin 12, out.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)
  outside : ∀ p, scope.protected p → ¬(localFrame s.sp).Contains p → out.mem.cells p = s.mem.cells p
  platform : NativeABIFields s out

private theorem expandedResult {profile base scope s entered out}
    (c : EntryInput profile base scope s) (prepared : Entered c entered)
    {a : Crypto.Ed25519.Expand.ARM64.Invocation (base + 720#64) (Expander.linkProfile profile)}
    (entry : CPUProjection a.cpu = CPUProjection (childEntry .expand entered))
    (pc : out.pc = base + 56#64) (stack : HashStack s.sp out.mem)
    (result : Crypto.Ed25519.Expand.ARM64.NativeResult a out)
    (seed : a.seed = prepared.expand.seed) (target : a.cpu.readReg64 .x1 = entered.sp)
    (platform : NativeABIFields entered out)
    (preserved : ∀ p, scope.protected p → ¬(Expander.writeArea s.sp).Contains p → out.mem.cells p = entered.mem.cells p) :
    Expanded c out := by
  have call := Expander.setup base entered a.cpu prepared.expand.pc entry
  have sp := result.abi.stack.trans call.2.1
  have saved := SavedArgs.from_expand prepared.expand.pc entry result.abi.saved
  rw [prepared.message, prepared.signature] at saved
  have key := seed.trans prepared.seed
  refine ⟨pc, result.abi.live, sp.trans prepared.expand.sp, saved, stack, ?_, ?_, ?_, ?_, platformCompose prepared.platform platform⟩
  · rw [sp, ← target, ← key]
    apply Vector.ext
    intro i hi
    simpa only [blockAt, Vector.getElem_ofFn, UInt8.ofBitVec_toBitVec] using
      congrArg UInt8.ofBitVec (result.scalar ⟨i, hi⟩)
  · rw [sp, ← target, ← key]
    apply Vector.ext
    intro i hi
    have eq := result.noncePrefix ⟨i, hi⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at eq
    simpa only [blockAt, Vector.getElem_ofFn, UInt8.ofBitVec_toBitVec] using congrArg UInt8.ofBitVec eq
  · intro i
    refine (readSized_cells_eq _ _ _ .X64 false ?_).trans (prepared.saves i)
    intro j fits
    change j < 8 at fits
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have frame := stackRegion_valid s.sp 1792 stack.space
    have tail := stackRegion_slice s.sp 1792 1696 96 (by decide)
    have foot : (⟨s.sp - 96#64, 96⟩ : Region).Valid :=
      tail ▸ regionSlice_valid (localFrame s.sp) 1696 96 frame (by change 1696 + 96 ≤ 1792; decide)
    have saved : (Crypto.HMACSHA256.regionSlice (localFrame s.sp) 1696 96).Contains
        (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j)) := tail ▸
      caller_region_contains_offset _ foot (8 * i.val + j) (by change 8 * i.val + j < 96; have := i.isLt; omega)
    have inside := regionSlice_inside (localFrame s.sp) 1696 96 frame (by change 1696 + 96 ≤ 1792; decide) _ saved
    exact preserved _ (.inr (c.owned.stack _ inside)) (fun other =>
      regionSlices_disjoint (localFrame s.sp) 0 1280 1696 96 frame
        (by decide) (by change 1696 + 96 ≤ 1792; decide) _ ⟨other, saved⟩)
  · intro p own outside
    exact (preserved p own (fun h => outside (workingInside stack.space h))).trans
      (prepared.outside p own outside)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem enter_expand_pair {profile base scopeL scopeR s t}
    (left : EntryInput profile base scopeL s) (right : EntryInput profile base scopeR t)
    (sameStack : s.sp = t.sp) (sameSeed : s.readReg64 .x0 = t.readReg64 .x0)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events, (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ 35407 ∧ Expanded left outL ∧ Expanded right outR := by
  obtain ⟨enteredL, runL, ⟨prepL⟩⟩ := enter left envL tick
  obtain ⟨enteredR, runR, ⟨prepR⟩⟩ := enter right envR tick
  let front := entryTrace base s.sp
  have schedL : ∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ front ⟨enteredL, fpcr⟩ := runL
  have schedR : ∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ front ⟨enteredR, fpcr⟩ := by
    dsimp only [front]
    rw [sameStack]
    exact runR
  have samePointer := prepL.input.trans (sameSeed.trans prepR.input.symm)
  have childStack : enteredL.sp = enteredR.sp := prepL.expand.sp.trans
    ((congrArg (· - 576#64) sameStack).trans prepR.expand.sp.symm)
  obtain ⟨outL, outR, tail, a, b, expandL, expandR, bound, seedL, seedR, targetL, targetR, pcL, pcR,
    valueL, valueR, frameL, frameR, viewL, viewR, platformL, platformR⟩ :=
    Expander.stage_pair prepL.expand prepR.expand childStack samePointer envL envR (tick + front.length)
  have stackL := (expandL 0#32).keepsStack s.sp (fun p h => .inr (left.owned.stack p h)) prepL.expand.resources.stack
  have stackR := (expandR 0#32).keepsStack t.sp (fun p h => .inr (right.owned.stack p h)) prepR.expand.resources.stack
  refine ⟨outL, outR, front ++ tail, fun fpcr => (schedL fpcr).append (expandL fpcr),
    fun fpcr => (schedR fpcr).append (expandR fpcr), ?_,
    expandedResult left prepL viewL pcL stackL valueL seedL targetL platformL frameL,
    expandedResult right prepR viewR pcR stackR valueR seedR targetR platformR frameR⟩
  · rw [List.length_append]
    change 8 + tail.length ≤ 35407
    omega

#print axioms enter_expand_pair

end Crypto.Ed25519.Sign.ARM64
