
import Proofs.Ed25519Expand.RISCV64Matched
import Proofs.Ed25519Expand.ReferenceBridge

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset callerLeave_keeps_status)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult)
open Crypto.Baseline (BorrowScope Region)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_index frameSlot_mem)
open Crypto.ARM64.Imported (read8_of_cell address_delta)

private theorem outside {p : Addr} {region : Region} (gap : region.bytes ≤ (p - region.base).toNat) :
    ¬region.Contains p := by
  rintro ⟨base, limit⟩
  rw [BitVec.toNat_sub_of_le (by exact base)] at gap
  omega

private theorem expandFrameNumbers (sp : Addr) (i : Fin 13) (j : Fin 8) :
    let p := sp - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    24 ≤ (p - (sp - 176#64)).toNat ∧ 32 ≤ (p - (sp - 176#64 + 24#64)).toNat ∧
      1184 ≤ (p - (sp - 176#64 - 1184#64)).toNat ∧ 64 ≤ (p - sp).toNat ∧
      p ≠ sp ∧ p ≠ sp + 31#64 := by
  let q := wordOffset i.val + BitVec.ofNat 64 j.val
  have point : sp - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val = sp + (-112#64 + q) := by
    simp only [q, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have eq (a b : Addr) : sp + a - (sp + b) = a - b := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      sp + a = a + sp := by ac_rfl
      _ = (a - b + b) + sp := by rw [BitVec.sub_add_cancel]
      _ = (a - b) + (sp + b) := by ac_rfl
  have numeric : ∀ (i : Fin 13) (j : Fin 8),
      let offset := -112#64 + (wordOffset i.val + BitVec.ofNat 64 j.val)
      24 ≤ (offset - (-176#64)).toNat ∧
        32 ≤ (offset - (-176#64 + 24#64)).toNat ∧
        1184 ≤ (offset - (-(176#64 + 1184#64))).toNat ∧
        64 ≤ offset.toNat ∧ offset ≠ 0#64 ∧ offset ≠ 31#64 := by decide +kernel
  have n := numeric i j
  have zero : sp + (-112#64 + q) ≠ sp := by
    intro h
    have equal := congrArg (fun p : Addr => p - sp) h
    change (sp + (-112#64 + q)) - sp = sp - sp at equal
    rw [address_delta, BitVec.sub_self] at equal
    exact n.2.2.2.2.1 equal
  have high : sp + (-112#64 + q) ≠ sp + 31#64 := by
    intro h
    have equal := congrArg (fun p : Addr => p - sp) h
    change (sp + (-112#64 + q)) - sp = (sp + 31#64) - sp at equal
    rw [address_delta, address_delta] at equal
    exact n.2.2.2.2.2 equal
  dsimp only
  rw [point]
  refine ⟨?_, ?_, ?_, ?_, zero, high⟩
  · rw [BitVec.sub_eq_add_neg sp, eq]
    exact n.1
  · rw [BitVec.sub_eq_add_neg sp, BitVec.add_assoc sp, eq]
    exact n.2.1
  · rw [BitVec.sub_sub sp, BitVec.sub_eq_add_neg sp, eq]
    exact n.2.2.1
  · rw [address_delta]
    exact n.2.2.2.1

private theorem saveStack (s : CPU) : (expandSave s).reg 2#5 = s.reg 2#5 - 176#64 := by
  have before := caller_enter_execution s 64
  unfold expandSave CPU.reg
  rw [before.1]
  change (s.put 2#5 (reservedStack s 64)).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl]
  rfl

private theorem pruneKeepsByte {shaBase : Addr} {s out : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (encoding : ExpandSeedPlacement (expandSave s) seed)
    (call : ReboundSeedCall shaBase (reboundHashEntry s) seed scope)
    (native : FramedPhysicalSeedResult call out)
    (output : (reboundHashEntry s).reg 11#5 = s.reg 11#5)
    (pt : out.reg 8#5 = s.reg 11#5)
    (addr : Addr) (header : 24 ≤ (addr - (s.reg 2#5 - 176#64)).toNat)
    (copy : 32 ≤ (addr - (s.reg 2#5 - 176#64 + 24#64)).toNat)
    (shaFrame : 1184 ≤ (addr - (s.reg 2#5 - 176#64 - 1184#64)).toNat)
    (digest : ¬ (⟨s.reg 11#5, 64⟩ : Region).Contains addr)
    (low : addr ≠ s.reg 11#5) (high : addr ≠ s.reg 11#5 + 31#64) :
    (runPrune out).mem.read8 addr = (expandSave s).mem.read8 addr := by
  let child := reboundHashEntry s
  have setup := expandHashEntry_effect (expandSave s) seed encoding
  have stack : child.reg 2#5 = s.reg 2#5 - 176#64 := setup.stack.trans (saveStack s)
  have apart : ¬ (Crypto.SHA512Blocks.RISCV64.Caller.callMemory shaBase call.sha.cpu call.sha.extent).scope.exclusive addr :=
    fun hit => by
      have source : child = call.sha.cpu := call.input.symm
      unfold Crypto.SHA512Blocks.RISCV64.Caller.callMemory Crypto.Keccak256.CallMemory.scope at hit
      change (⟨call.sha.cpu.reg 11#5, 64⟩ : Region).Contains addr ∨
        (⟨call.sha.cpu.reg 2#5 - 1184#64, 1184⟩ : Region).Contains addr at hit
      rw [← source] at hit
      rcases hit with inDigest | inStack
      · exact digest (output ▸ inDigest)
      · exact outside (region := ⟨child.reg 2#5 - 1184#64, 1184⟩) (by change 1184 ≤ (addr - (child.reg 2#5 - 1184#64)).toNat; rw [stack]; exact shaFrame) inStack
  have kept := expandHashEntry_keepsOutside (expandSave s) seed encoding addr
    (by rw [saveStack]; exact header) (by rw [saveStack]; exact copy)
  exact (read8_of_cell addr (runPrune_outside out addr (pt.symm ▸ low) (pt.symm ▸ high))).trans
    ((native.frame addr apart).trans (read8_of_cell addr kept))

def SaveOutputApart (s : CPU) : Prop :=
  ∀ (i : Fin 13) (j : Fin 8),
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    ¬ (⟨s.reg 11#5, 64⟩ : Region).Contains p ∧ p ≠ s.reg 11#5 ∧ p ≠ s.reg 11#5 + 31#64

private theorem frameByte {shaBase : Addr} {s out : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (encoding : ExpandSeedPlacement (expandSave s) seed)
    (call : ReboundSeedCall shaBase (reboundHashEntry s) seed scope)
    (native : FramedPhysicalSeedResult call out)
    (output : (reboundHashEntry s).reg 11#5 = s.reg 11#5)
    (pt : out.reg 8#5 = s.reg 11#5) (apart : SaveOutputApart s) (i : Fin 13) (j : Fin 8) :
    let addr := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (runPrune out).mem.read8 addr = (expandSave s).mem.read8 addr := by
  let addr := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  obtain ⟨header, copy, shaFrame, _, _, _⟩ := expandFrameNumbers (s.reg 2#5) i j
  obtain ⟨digest, low, high⟩ := apart i j
  exact pruneKeepsByte encoding call native output pt addr header copy shaFrame digest low high

private theorem savedWord {shaBase : Addr} {s out : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (encoding : ExpandSeedPlacement (expandSave s) seed)
    (call : ReboundSeedCall shaBase (reboundHashEntry s) seed scope)
    (native : FramedPhysicalSeedResult call out)
    (output : (reboundHashEntry s).reg 11#5 = s.reg 11#5)
    (pt : out.reg 8#5 = s.reg 11#5) (apart : SaveOutputApart s) (i : Fin 13) :
    (runPrune out).mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register := by
  let addr := savedBase s + wordOffset i.val
  have bytes (j : Fin 8) : (runPrune out).mem.read8 (addr + BitVec.ofNat 64 j.val) =
      (expandSave s).mem.read8 (addr + BitVec.ofNat 64 j.val) := frameByte encoding call native output pt apart i j
  have b0 : _ = _ := bytes (0 : Fin 8)
  have b1 : _ = _ := bytes (1 : Fin 8)
  have b2 : _ = _ := bytes (2 : Fin 8)
  have b3 : _ = _ := bytes (3 : Fin 8)
  have b4 : _ = _ := bytes (4 : Fin 8)
  have b5 : _ = _ := bytes (5 : Fin 8)
  have b6 : _ = _ := bytes (6 : Fin 8)
  have b7 : _ = _ := bytes (7 : Fin 8)
  have word : (runPrune out).mem.read64 addr = (expandSave s).mem.read64 addr := by
    unfold Arm64.Memory.read64
    exact congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append)
      (congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append) (congrArg₂ (BitVec.append)
      (congrArg₂ (BitVec.append) b7 b6) b5) b4) b3) b2) b1) b0
  exact word.trans (caller_enter_saved s 64 i)

private theorem restoreExpansion_abi (s body : CPU)
    (stack : body.reg 2#5 + 64#64 = savedBase s) (status : body.reg 10#5 = 0#64)
    (words : ∀ i : Fin 13, body.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register)
    (even : (s.reg 1#5).toNat % 2 = 0) :
    CallABIResult s (execute (callerLeave 64) body) := by
  refine ⟨?_, ?_, (callerLeave_keeps_status body 64).trans status, ?_⟩
  · rw [caller_return_stack]
    change body.reg 2#5 + (64#64 + 112#64) = _
    rw [← BitVec.add_assoc, stack, savedBase, BitVec.sub_add_cancel]
  · rw [caller_return_pc]
    change body.mem.read64 (body.reg 2#5 + 64#64) &&& ~~~(1#64) = s.reg 1#5
    rw [stack]
    have link : body.mem.read64 (savedBase s) = s.reg 1#5 := by simpa [wordOffset] using words 0
    rw [link]
    exact align_link _ even
  · intro i
    rw [caller_return_slot 64 body _ (frameSlot_mem i), frameSlotAddress, savedOffset, frameSlot_index i]
    change body.mem.read64 (body.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val)) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 64 = 64#64 from rfl, stack]
    exact words i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reboundExpandABI {shaBase tailBase : Addr} {s out : CPU} {seed : Vector UInt8 32} {scope : BorrowScope}
    (encoding : ExpandSeedPlacement (expandSave s) seed)
    (call : ReboundSeedCall shaBase (reboundHashEntry s) seed scope)
    (native : FramedPhysicalSeedResult call out)
    (tail : ExpandAfterSeedMemory tailBase (reboundHashEntry s))
    (output : (reboundHashEntry s).reg 11#5 = s.reg 11#5)
    (apart : SaveOutputApart s) (even : (s.reg 1#5).toNat % 2 = 0) : CallABIResult s (expandAfterPrune out) := by
  have sp := (runPrune_effect out).stack.trans (native.native.abi.stack.trans
    ((expandHashEntry_effect (expandSave s) seed encoding).stack.trans (saveStack s)))
  have offset (p : Addr) : p - 176#64 + 64#64 = p - 112#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have frame : (runPrune out).reg 2#5 + 64#64 = savedBase s :=
    (congrArg (fun p : Addr => p + 64#64) sp).trans (offset (s.reg 2#5))
  have ptr : out.reg 8#5 = s.reg 11#5 :=
    (native.native.abi.saved ⟨1, by decide⟩).trans (tail.digestPtr.trans output)
  have status : (runPrune out).reg 10#5 = 0#64 := by
    have fromLoad : (clampLoaded out).reg 10#5 = out.reg 10#5 :=
      execute_keeps_register clampLoadCode out 10#5 (by decide +kernel)
    have fromMask : (clampMasked out).reg 10#5 = (clampLoaded out).reg 10#5 := by
      change ((clampLoaded out).advance 4 |>.put 5#5 _).reg 10#5 = _
      rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance]
    have fromStore : (runPrune out).reg 10#5 = (clampMasked out).reg 10#5 := by
      rw [runPrune_split]
      exact execute_keeps_register clampStoreCode _ 10#5 (by decide +kernel)
    have eq := fromStore.trans (fromMask.trans fromLoad)
    exact eq.trans native.native.abi.status
  exact restoreExpansion_abi s _ frame status (savedWord encoding call native output ptr apart) even

private theorem expandSavedDest (s : CPU) : (expandSave s).reg 11#5 = s.reg 11#5 := by
  have step := caller_enter_execution s 64
  unfold expandSave CPU.reg
  rw [step.1]
  change (s.put 2#5 (reservedStack s 64)).reg 11#5 = s.reg 11#5
  rw [Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide)]

private theorem expandDigestPointer (s : CPU) (seed : Vector UInt8 32)
    (prepare : ExpandSeedPlacement (expandSave s) seed) :
    (reboundHashEntry s).reg 11#5 = s.reg 11#5 :=
  (expandHashEntry_effect (expandSave s) seed prepare).dest.trans (expandSavedDest s)

structure FullExpansionResult (s out : CPU) (seed : Vector UInt8 32) : Prop where
  abi : CallABIResult s out
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  scalar : ∀ i : Fin 32, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
    (Crypto.Reference.Ed25519ExpandRFC.reference seed).1[i.val].toBitVec
  noncePrefix : ∀ i : Fin 32, out.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 (32 + i.val)) =
    (Crypto.Reference.Ed25519ExpandRFC.reference seed).2[i.val].toBitVec

set_option maxRecDepth 8192 in
private theorem reboundExpandPlatform {s out : CPU} {seed : Vector UInt8 32}
    (hash : PhysicalSeedResult (reboundHashEntry s) out seed)
    (r : Reg) (platform : r = 3#5 ∨ r = 4#5) :
    (expandAfterPrune out).reg r = s.reg r := by
  have before : (reboundHashEntry s).reg r = s.reg r := by
    unfold reboundHashEntry expandHashEntry expandCopied expandHeaderRun expandSave
    rcases platform with rfl | rfl
    all_goals
      refine (execute_keeps_register expandCall _ _ (by decide +kernel)).trans ?_
      refine (execute_keeps_register expandCopy _ _ (by decide +kernel)).trans ?_
      refine (execute_keeps_register expandHeader _ _ (by decide +kernel)).trans ?_
      exact execute_keeps_register (callerEnter 64) _ _ (by decide +kernel)
  have after : (expandAfterPrune out).reg r = out.reg r := by
    unfold expandAfterPrune
    rcases platform with rfl | rfl
    all_goals
      refine (execute_keeps_register (callerLeave 64) _ _ (by decide +kernel)).trans ?_
      exact runPrune_platform out _ (by decide)
  exact after.trans ((hash.platform r platform).trans before)

private theorem prefixResult {s out : CPU} {seed : Vector UInt8 32}
    (hash : PhysicalSeedResult s out seed) (target : out.reg 8#5 = s.reg 11#5) (i : Fin 32) :
    (expandAfterPrune out).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 (32 + i.val)) =
      (Crypto.Reference.Ed25519ExpandRFC.reference seed).2[i.val].toBitVec := by
  let j : Fin 64 := ⟨32 + i.val, by omega⟩
  let p := s.reg 11#5 + BitVec.ofNat 64 j.val
  have low : p ≠ out.reg 8#5 := by
    rw [target]
    intro eq
    have same := congrArg (fun v : Addr => v - s.reg 11#5) eq
    change s.reg 11#5 + BitVec.ofNat 64 j.val - s.reg 11#5 = s.reg 11#5 - s.reg 11#5 at same
    rw [BitVec.add_comm (s.reg 11#5), BitVec.add_sub_cancel, BitVec.sub_self] at same
    have := congrArg BitVec.toNat same
    simp [j, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : 32 + i.val < 2^64)] at this
    have small := i.isLt
    omega
  have high : p ≠ out.reg 8#5 + 31#64 := by
    rw [target]
    intro eq
    have same := congrArg (fun v : Addr => v - s.reg 11#5) eq
    change s.reg 11#5 + BitVec.ofNat 64 j.val - s.reg 11#5 = s.reg 11#5 + 31#64 - s.reg 11#5 at same
    rw [BitVec.add_comm (s.reg 11#5), BitVec.add_sub_cancel, BitVec.add_comm (s.reg 11#5), BitVec.add_sub_cancel] at same
    have := congrArg BitVec.toNat same
    simp [j, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega : 32 + i.val < 2^64)] at this
    have small := i.isLt
    omega
  have keeps := read8_of_cell p (runPrune_outside out p low high)
  unfold expandAfterPrune
  rw [caller_return_memory, keeps, hash.bytes j, rfc_agrees]
  change (hashSeed seed)[j.val].toBitVec =
    (Vector.ofFn fun k : Fin 32 => (hashSeed seed)[32 + k.val]!)[i.val].toBitVec
  simp only [Vector.getElem_ofFn, j]
  rw [getElem!_pos]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem fullReboundExpand_matched {base shaBase : Addr} {scope : BorrowScope} {s t : CPU}
    {seedS seedT : Vector UInt8 32} (a : ReboundExpandEntry base shaBase scope s seedS)
    (b : ReboundExpandEntry base shaBase scope t seedT) (same : PublicFlow [0, 2, 10, 11] s t)
    (encS : ExpandSeedPlacement (expandSave s) seedS) (encT : ExpandSeedPlacement (expandSave t) seedT)
    (apartS : SaveOutputApart s) (apartT : SaveOutputApart t)
    (returnS : (s.reg 1#5).toNat % 2 = 0) (returnT : (t.reg 1#5).toNat % 2 = 0) :
    ∃ events outS outT, BorrowedSailTrace scope.protected s events outS ∧
      BorrowedSailTrace scope.protected t events outT ∧
      FullExpansionResult s outS seedS ∧ FullExpansionResult t outT seedT ∧ events.length ≤ 45232 := by
  obtain ⟨first, preS, preT, calls, preCount⟩ := reboundExpandSetup_matched a.prelude b.prelude a.rights b.rights same
  have prePublic : PublicFlow [0, 2, 10, 11] (reboundHashEntry s) (reboundHashEntry t) := calls
  obtain ⟨digest, hs, ht, hashS, hashT, resultS, resultT, digestCount⟩ :=
    reboundSeed_matched a.sha b.sha (prePublic.regs 2#5 (by decide))
      (prePublic.regs 10#5 (by decide)) (prePublic.regs 11#5 (by decide))
  have beforeS := preS.append hashS
  have beforeT := preT.append hashT
  have ampS := reboundPruneAdmission a.tail hashS resultS.native
  have ampT := reboundPruneAdmission b.tail hashT resultT.native
  have pub := branchRegisters resultS.native resultT.native prePublic a.tail.digestPtr b.tail.digestPtr
    (ampS.origin.trans ampT.origin.symm)
  obtain ⟨last, pruneS, pruneT, pruneCount⟩ := reboundPrune_matched
    (ed25519Prune_fromMemory ampS) (ed25519Prune_fromMemory ampT)
    (a.rights.preserved beforeS.permissions) (b.rights.preserved beforeT.permissions) pub
  have pointerS := expandDigestPointer s seedS encS
  have pointerT := expandDigestPointer t seedT encT
  have abiS := reboundExpandABI encS a.sha resultS a.tail pointerS apartS returnS
  have abiT := reboundExpandABI encT b.sha resultT b.tail pointerT apartT returnT
  refine ⟨_, _, _, beforeS.append pruneS, beforeT.append pruneT, ⟨abiS, reboundExpandPlatform resultS.native, ?_, ?_⟩,
    ⟨abiT, reboundExpandPlatform resultT.native, ?_, ?_⟩, ?_⟩
  · intro i
    rw [← pointerS, rfc_agrees]
    exact reboundPrune_reference resultS.native ((resultS.native.abi.saved ⟨1, by decide⟩).trans a.tail.digestPtr) i
  · intro i
    rw [← pointerS]
    exact prefixResult resultS.native ((resultS.native.abi.saved ⟨1, by decide⟩).trans a.tail.digestPtr) i
  · intro i
    rw [← pointerT, rfc_agrees]
    exact reboundPrune_reference resultT.native ((resultT.native.abi.saved ⟨1, by decide⟩).trans b.tail.digestPtr) i
  · intro i
    rw [← pointerT]
    exact prefixResult resultT.native ((resultT.native.abi.saved ⟨1, by decide⟩).trans b.tail.digestPtr) i
  · simp only [List.length_append]
    omega

end Crypto.Ed25519.Expand.RISCV64
