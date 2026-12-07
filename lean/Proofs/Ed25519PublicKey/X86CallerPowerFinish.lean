import Proofs.Ed25519PublicKey.X86CallerPowerLoopMath
import Proofs.Ed25519PublicKey.X86CallerPowerLoopFrame
import Proofs.Ed25519PublicKey.X86CallerPowerABI
import Proofs.Ed25519PublicKey.X86CallerPowerInitialMath

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.X86_64 (byteView savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (address_delta)
open Crypto.X25519.Invert (exponentWord)

structure CallerPowerMemory (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  entry : PowerEntryMemory (imageBase windows root .fieldPower) auth s
  field : fieldLoaded .mul (imageBase windows root .fieldPower + 368#64) s
  fieldCode : CodeAuthority (fieldImage .mul) (imageBase windows root .fieldPower + 368#64) auth
  loopRead : FieldReadBytes auth (callerStack s 72#64 - 80#64) 144
  loopWrite : FieldWriteBytes auth (callerStack s 72#64 - 80#64) 144
  readSaved : FieldReadBytes auth (savedBase s) 56
  out : FieldWriteBytes auth (s.regs.get .rdx) 32
  target : s.regs.get .rdx = s.regs.get .rsp + 8#64
  expRead : FieldReadBytes auth (s.regs.get .rsi) 32
  expReadonly : ∀ j < 32, ¬auth.writable (s.regs.get .rsi + BitVec.ofNat 64 j)
  expWords : ∀ j : Fin 4, s.mem.readSize .q (s.regs.get .rsi + BitVec.ofNat 64 (8 * j.val)) = exponentWord j.val
  inSavedApart : ∀ j : Fin 32, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - savedBase s).toNat
  inCopyApart : ∀ j : Fin 32, 32 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - callerStack s 72#64).toNat
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

private theorem powerLoopFieldRead {auth s} (grant : FieldReadBytes auth (callerStack s 72#64 - 80#64) 144) :
    FieldReadBytes auth (callerStack s 72#64) 64 := by
  intro j fit
  have shifted : callerStack s 72#64 =
      (callerStack s 72#64 - 80#64) + BitVec.ofNat 64 80 := (BitVec.sub_add_cancel _ _).symm
  rw [shifted, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant (80 + j) (by omega)

private theorem powerLoopFieldWrite {auth s} (grant : FieldWriteBytes auth (callerStack s 72#64 - 80#64) 144) :
    FieldWriteBytes auth (callerStack s 72#64) 64 := by
  intro j fit
  have shifted : callerStack s 72#64 =
      (callerStack s 72#64 - 80#64) + BitVec.ofNat 64 80 := (BitVec.sub_add_cancel _ _).symm
  rw [shifted, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant (80 + j) (by omega)

structure PowerCallerStart (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  entry : CallerPowerEntryProof (imageBase windows root .fieldPower) auth s
  path : LinkedPath windows root auth s (powerEntered s)
  input : PowerLoopReferenceInputs windows root auth s (fieldAt s (s.regs.get .rdi))
  args : PowerEntryValues s

set_option maxRecDepth 8192 in
theorem callerPowerStart_fromMemory {windows root auth s} (mem : CallerPowerMemory windows root auth s) :
    PowerCallerStart windows root auth s := by
  let start := powerEntered s
  let base := imageBase windows root .fieldPower
  have entry := callerPowerEntry_fromMemory mem.entry
  have path : LinkedPath windows root auth s start :=
    LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) entry.path
  have args := callerPowerEntry_values s mem.entry.live mem.inSavedApart mem.inCopyApart
  have table : PowerCallerExponent auth start := by
    refine ⟨args.table.symm ▸ mem.expRead, ?_, ?_⟩
    · intro j fit
      rw [args.table]
      exact mem.expReadonly j fit
    · obtain ⟨_, trace⟩ := path
      intro j
      rw [args.table, ← mem.expWords j, Crypto.X86_64.byteView_read64, Crypto.X86_64.byteView_read64]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro k
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun b : BitVec 8 => some (none, b))
        (trace.keepsReadOnly _ (mem.expReadonly (8 * j.val + k.val) (by have := j.isLt; have := k.isLt; omega)))
  have savedPath := path
  obtain ⟨_, replay⟩ := path
  have mulCode := mem.field
  rw [nativeLoaded] at mulCode
  have fields := replay.keepsText mulCode mem.fieldCode
  rw [← nativeLoaded] at fields
  have scratch : start.regs.get .rsp - 80#64 = callerStack s 72#64 - 80#64 := congrArg (· - 80#64) entry.stack
  have m : PowerMultiplyMemory base auth start :=
    ⟨replay.keepsText mem.entry.text mem.entry.code, mem.entry.code, fields, mem.fieldCode,
      entry.stack.symm ▸ powerLoopFieldRead mem.loopRead, entry.stack.symm ▸ powerLoopFieldWrite mem.loopWrite,
      scratch.symm ▸ (fun j fit => mem.loopRead j (by omega)), scratch.symm ▸ (fun j fit => mem.loopWrite j (by omega))⟩
  exact ⟨entry, savedPath, ⟨⟨entry.rip, entry.live, entry.index⟩, m, table, args.one, args.input⟩, args⟩

private theorem powerOutputApart (s done : Cpu) (stack : done.regs.get .rsp = callerStack s 72#64)
    (target : done.regs.get .rbx = s.regs.get .rsp + 8#64) : ReadingCopy done 32 4 := by
  have output : done.regs.get .rbx = callerStack s 72#64 + 128#64 := by
    rw [target, callerStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  intro i j
  have away : (32 + 8 * i.val + j.val) < 128 := by have := i.isLt; have := j.isLt; omega
  have h := slotGap (callerStack s 72#64) (32 + 8 * i.val + j.val) 128 (by omega) (by decide)
    32 (by decide) (Or.inl away)
  unfold stackCopySource stackCopyTarget
  rw [stack, output, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
  simpa only [Nat.add_assoc] using (le_trans (show 8 * i.val ≤ 32 by have := i.isLt; omega) h)

private theorem powerLoopSavedPosition (s : Cpu) (i : Fin 56) :
    savedBase s + BitVec.ofNat 64 i.val = (callerStack s 72#64 - 80#64) + BitVec.ofNat 64 (152 + i.val) := by
  have base : savedBase s = (callerStack s 72#64 - 80#64) + 152#64 := by
    rw [savedBase, callerStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base, BitVec.add_assoc, ← show BitVec.ofNat 64 152 = 152#64 from rfl, ← BitVec.ofNat_add]

private theorem powerLoopFrame {windows root auth s} (start : PowerCallerStart windows root auth s)
    (live : s.ms = none) :
    PowerSavedCells s (powerFinished (imageBase windows root .fieldPower) s) := by
  intro i
  let p := savedBase s + BitVec.ofNat 64 i.val
  have gap : 144 ≤ (p - ((powerEntered s).regs.get .rsp - 80#64)).toNat := by
    rw [start.entry.stack, show p = _ from powerLoopSavedPosition s i, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have preserved := callerPowerLoop_keepsExterior start.input.initial start.input.memory start.input.table
    255 (by decide) p gap
  exact (congrArg (fun b : BitVec 8 => some (none, b)) preserved).trans (callerPowerEntry_keepsSaved s live i)

private theorem powerCopyFrame {s done : Cpu} (stack : done.regs.get .rsp = callerStack s 72#64)
    (target : done.regs.get .rbx = s.regs.get .rsp + 8#64) (active : done.ms = none)
    (saved : PowerSavedCells s done) : PowerSavedCells s (run powerOutputCode done) := by
  have reading := powerOutputApart s done stack target
  have copied := stackCopyPrefix_effect done 32 4 active reading 4 (by decide)
  have output : done.regs.get .rbx = s.regs.get .rsp + 8#64 := target
  intro i
  let p := savedBase s + BitVec.ofNat 64 i.val
  have gap : 32 ≤ (p - stackCopyTarget done).toNat := by
    have ptr : s.regs.get .rsp + 8#64 = savedBase s + 56#64 := by
      rw [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [stackCopyTarget, output, ptr]
    exact slotGap _ i.val 56 (by have := i.isLt; omega) (by decide) 32 (by decide) (Or.inl i.isLt)
  have same : (byteView (run powerOutputCode done).mem).cells p = (byteView done.mem).cells p := by
    rw [powerCopy_code, copied.mem]
    exact writeWords_outside _ _ _ 4 _ gap
  exact same.trans (saved i)

structure CallerPowerProof (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  path : LinkedPath windows root auth s (powerReturned (imageBase windows root .fieldPower) s)
  place : PowerPlacement (imageBase windows root .fieldPower) auth s
  math : PowerReturnMath (imageBase windows root .fieldPower) s
  restore : PowerNativeRestored s (powerStatusReady (powerOutput (imageBase windows root .fieldPower) s))
  outputPC : (powerOutput (imageBase windows root .fieldPower) s).rip =
    imageBase windows root .fieldPower + 197#64
  outputSP : (powerOutput (imageBase windows root .fieldPower) s).regs.get .rsp = callerStack s 72#64

private structure PowerTailProof (windows : Bool) (root : Val) (auth : Authority) (s done : Cpu) : Prop where
  copy : PowerAccess (imageBase windows root .fieldPower) auth done powerOutputCode
  finish : PowerAccess (imageBase windows root .fieldPower) auth (run powerOutputCode done) powerNativeRestore
  live : (run powerOutputCode done).ms = none
  target : canonical ((run powerOutputCode done).mem.readSize .q
    ((run powerOutputCode done).regs.get .rsp + 72#64 + 48#64)) = true
  restore : PowerNativeRestored s (powerStatusReady (run powerOutputCode done))
  pc : (run powerOutputCode done).rip = imageBase windows root .fieldPower + 197#64
  stack : (run powerOutputCode done).regs.get .rsp = callerStack s 72#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
private theorem callerPower_tail {windows root auth s done}
    (mem : CallerPowerMemory windows root auth s)
    (advance : PowerMultiplyMemory (imageBase windows root .fieldPower) auth done)
    (stack : done.regs.get .rsp = callerStack s 72#64)
    (ptr : done.regs.get .rbx = s.regs.get .rdx)
    (pc : done.rip = imageBase windows root .fieldPower + 162#64) (live : done.ms = none)
    (inputFrame : PowerSavedCells s done) : PowerTailProof windows root auth s done := by
  let output := run powerOutputCode done
  have read : FieldReadBytes auth (done.regs.get .rsp + 32#64) 32 := by
    intro j fit
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
    exact advance.read (32 + j) (by omega)
  have copy := callerPowerCopy_fromMemory advance.code advance.image pc live read (ptr.symm ▸ mem.out)
  have frame := powerCopyFrame stack (ptr.trans mem.target) live inputFrame
  let ready := powerStatusReady output
  have view := powerStatus_frame output copy.live
  have keep : PowerSavedCells s ready := by
    intro i
    rw [show ready.mem = output.mem from view.1]
    exact frame i
  have restore := callerPower_nativeRestore mem.entry.live view.2.2.2
    (view.2.1.trans (copy.stack.trans stack)) keep mem.link
  have slot : output.regs.get .rsp + 72#64 = savedBase s := by rw [← view.2.1]; exact restore.slot
  have saved : FieldReadBytes auth (output.regs.get .rsp + 72#64) 56 := slot.symm ▸ mem.readSaved
  have target : canonical (output.mem.readSize .q (output.regs.get .rsp + 72#64 + 48#64)) = true := by
    rw [← view.2.1, ← view.1]
    exact restore.target
  have finish := callerPowerRestore_fromMemory ⟨copy.text, mem.entry.code, copy.pc, copy.live, target, saved⟩
  exact ⟨copy.placement, finish, copy.live, target, restore, copy.pc, copy.stack.trans stack⟩

private theorem powerTail_linked {windows root auth s done} (tail : PowerTailProof windows root auth s done) :
    LinkedPath windows root auth done (run powerNativeRestore (run powerOutputCode done)) :=
  let path : PowerPath (imageBase windows root .fieldPower) auth done (run powerNativeRestore (run powerOutputCode done)) :=
    .trans (.fragment (MachineSeedPath.fragment tail.copy)) (.fragment (MachineSeedPath.fragment tail.finish))
  LinkedPath.fromControlled (routine := .fieldPower) (fun _ => rfl) path

set_option maxRecDepth 8192 in
private theorem powerCallerAssembly {windows root auth s}
    (first : PowerCallerStart windows root auth s)
    (loop : CallerPowerLoop windows root auth s 255)
    (last : PowerTailProof windows root auth s (powerFinished (imageBase windows root .fieldPower) s))
    (gap : ReadingCopy (powerFinished (imageBase windows root .fieldPower) s) 32 4)
    (ptr : (powerFinished (imageBase windows root .fieldPower) s).regs.get .rbx = s.regs.get .rdx) :
    CallerPowerProof windows root auth s := by
  let base := imageBase windows root .fieldPower
  let done := powerFinished base s
  have after : LinkedPath windows root auth done (powerReturned base s) := powerTail_linked last
  have path : LinkedPath windows root auth s (powerReturned base s) :=
    first.path.trans (loop.path.trans after)
  have execution : PowerPlacement base auth s :=
    ⟨first.entry.save, first.entry.setup, fun i => loop.placements i i.isLt, last.copy, last.finish⟩
  have math : PowerReturnMath base s :=
    ⟨callerPowerLoop_reference first.input, gap, ptr, loop.live, last.live, last.target⟩
  exact ⟨path, execution, math, last.restore, last.pc, last.stack⟩

private structure PowerTailInputs (windows : Bool) (root : Val) (auth : Authority) (s done : Cpu) : Prop where
  memory : PowerMultiplyMemory (imageBase windows root .fieldPower) auth done
  stack : done.regs.get .rsp = callerStack s 72#64
  dst : done.regs.get .rbx = s.regs.get .rdx
  pc : done.rip = imageBase windows root .fieldPower + 162#64
  live : done.ms = none

private theorem powerTailInputsOfRun {windows root auth s done}
    (first : PowerCallerStart windows root auth s)
    (run : LinkedPath windows root auth (powerEntered s) done)
    (stack : done.regs.get .rsp = (powerEntered s).regs.get .rsp)
    (dst : done.regs.get .rbx = (powerEntered s).regs.get .rbx)
    (pc : done.rip = imageBase windows root .fieldPower + 162#64) (live : done.ms = none) :
    PowerTailInputs windows root auth s done :=
  ⟨first.input.memory.follow run stack, stack.trans first.entry.stack, dst.trans first.args.target, pc, live⟩

private theorem powerTailFromInputs {windows root auth s done}
    (mem : CallerPowerMemory windows root auth s)
    (args : PowerTailInputs windows root auth s done) (kept : PowerSavedCells s done) :
    PowerTailProof windows root auth s done ∧ ReadingCopy done 32 4 :=
  ⟨callerPower_tail mem args.memory args.stack args.dst args.pc args.live kept,
    powerOutputApart s done args.stack (args.dst.trans mem.target)⟩

private theorem powerFinished_eq_prefix (base : Val) (s : Cpu) : powerFinished base s = powerPrefix base s 255 := rfl

set_option maxRecDepth 8192 in
private theorem powerCallerWithLoop {windows root auth s} (mem : CallerPowerMemory windows root auth s)
    (first : PowerCallerStart windows root auth s) (loop : CallerPowerLoop windows root auth s 255)
    (kept : PowerSavedCells s (powerFinished (imageBase windows root .fieldPower) s)) :
    CallerPowerProof windows root auth s := by
  let base := imageBase windows root .fieldPower
  let done := powerPrefix base s 255
  have args : PowerTailInputs windows root auth s done :=
    powerTailInputsOfRun first loop.path loop.stack loop.output
      (by simpa only [if_neg (by decide : ¬ 255 < 255)] using loop.pc) loop.live
  have same : powerFinished base s = done := powerFinished_eq_prefix base s
  have actual : PowerTailInputs windows root auth s (powerFinished base s) :=
    Eq.mpr (congrArg (PowerTailInputs windows root auth s) same) args
  have last := powerTailFromInputs mem actual kept
  exact powerCallerAssembly first loop last.1 last.2 actual.dst

set_option maxRecDepth 8192 in
theorem callerPower_fromMemory {windows root auth s} (mem : CallerPowerMemory windows root auth s) :
    CallerPowerProof windows root auth s := by
  let first := callerPowerStart_fromMemory mem
  have loop : CallerPowerLoop windows root auth s 255 :=
    callerPowerLoop_fromStart first.input.initial first.input.memory first.input.table 255 (by decide)
  exact powerCallerWithLoop mem first loop (powerLoopFrame first mem.entry.live)

end Crypto.Ed25519.PublicKey.X86_64
