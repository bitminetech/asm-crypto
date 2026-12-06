import Proofs.Ed25519PublicKey.X86CallerPointCoreABI
import Proofs.Ed25519PublicKey.X86CallerPointRoundDispatch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (callerStack CodeAuthority)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (SpanOutside)

def pointRoundStackFloor (s : Cpu) : Val := s.regs.get .rsp - 720#64

structure PointRoundStack (auth : Authority) (s : Cpu) : Prop where
  read : FieldReadBytes auth (pointRoundStackFloor s) 1104
  write : FieldWriteBytes auth (pointRoundStackFloor s) 976

theorem roundRead {auth s} (mem : PointRoundStack auth s) (offset extent : Nat) (fit : offset + extent ≤ 1104) :
    FieldReadBytes auth (pointRoundStackFloor s + BitVec.ofNat 64 offset) extent := by
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mem.read (offset + j) (by omega)

theorem roundWrite {auth s} (mem : PointRoundStack auth s) (offset extent : Nat) (fit : offset + extent ≤ 976) :
    FieldWriteBytes auth (pointRoundStackFloor s + BitVec.ofNat 64 offset) extent := by
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mem.write (offset + j) (by omega)

def roundCoreOffset : PointOperation → Nat
  | .addition => 80
  | .doubling => 272

def roundResultOffset : PointOperation → Nat
  | .addition => 848
  | .doubling => 720

structure PointRoundCoreStack (op : PointOperation) (auth : Authority) (s : Cpu) : Prop where
  read : FieldReadBytes auth (pointRoundStackFloor s) 1104
  below : FieldWriteBytes auth (pointRoundStackFloor s) 720
  result : FieldWriteBytes auth (pointRoundStackFloor s + BitVec.ofNat 64 (roundResultOffset op)) 128

private theorem roundCoreRead {op auth s} (mem : PointRoundCoreStack op auth s)
    (offset extent : Nat) (fit : offset + extent ≤ 1104) :
    FieldReadBytes auth (pointRoundStackFloor s + BitVec.ofNat 64 offset) extent := by
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mem.read (offset + j) (by omega)

private theorem roundCoreBelow {op auth s} (mem : PointRoundCoreStack op auth s)
    (offset extent : Nat) (fit : offset + extent ≤ 720) :
    FieldWriteBytes auth (pointRoundStackFloor s + BitVec.ofNat 64 offset) extent := by
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact mem.below (offset + j) (by omega)

theorem PointRoundStack.core {auth s} (mem : PointRoundStack auth s) (op : PointOperation) :
    PointRoundCoreStack op auth s :=
  ⟨mem.read, fun j fit => mem.write j (by omega),
    roundWrite mem (roundResultOffset op) 128 (by cases op <;> decide)⟩

theorem callerRoundCore_stack {op base auth s} (dispatch : CallerPointRoundDispatch op base auth s) :
    callerStack (roundCallEntry op s) (pointOwnFrame op) =
      pointRoundStackFloor s + BitVec.ofNat 64 (roundCoreOffset op) := by
  rw [callerStack, dispatch.stack, pointRoundStackFloor, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  simp only [BitVec.add_assoc]
  cases op <;> rfl

theorem callerRoundCore_arguments {op base auth s}
    (dispatch : CallerPointRoundDispatch op base auth s) (live : s.ms = none) :
    let called := roundCallEntry op s
    (called.regs.get .rdi = pointRoundStackFloor s + BitVec.ofNat 64 (roundResultOffset op)) ∧
    (called.regs.get .rsi = pointRoundStackFloor s + 720#64) ∧
    (op = .addition → called.regs.get .rdx = pointRoundStackFloor s + 976#64) := by
  let called := roundCallEntry op s
  let ready := roundCallReady op s
  have args := mulSetup_view op s live
  have keep (r : GPR) (safe : r ≠ .rsp) :
      called.regs.get r = ready.regs.get r :=
    pushed_preserves ready (mulSetupDisplacement op) dispatch.call.live dispatch.call.canonical r safe
  refine ⟨?_, ?_, ?_⟩
  · rw [keep .rdi (by decide), show ready.regs.get .rdi = _ from args.output, pointRoundArgsAddress.eq_def,
      pointRoundStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    cases op <;> rfl
  · rw [keep .rsi (by decide), show ready.regs.get .rsi = _ from args.left, pointRoundStackFloor, BitVec.sub_add_cancel]
  · intro add
    rw [keep .rdx (by decide), show ready.regs.get .rdx = _ from args.right add,
      pointRoundStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

structure PointRoundCoefficient (op : PointOperation) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  bytes : op = .addition → FieldReadBytes auth (base + roundTargetOffset op + 3856#64) 32
  scratch : op = .addition → SpanOutside (base + roundTargetOffset op + 3856#64) (pointRoundStackFloor s)
  link : op = .addition → ∀ j : Fin 32,
    8 ≤ (base + roundTargetOffset op + 3856#64 + BitVec.ofNat 64 j.val -
      (pointRoundStackFloor s + 72#64)).toNat

theorem pointRoundCoreEntry {op base auth s} (mem : PointRoundCoreStack op auth s)
    (dispatch : CallerPointRoundDispatch op base auth s) (live : s.ms = none)
    (linked : PointFieldLinked op (base + roundTargetOffset op) auth (roundCallEntry op s)) :
    PointCoreEntryMemory op (base + roundTargetOffset op) auth (roundCallEntry op s) := by
  have regs := callerRoundCore_arguments dispatch live
  refine ⟨linked.text, linked.code, dispatch.pc, dispatch.native.live, ?_, ?_, ?_⟩
  · rw [callerRoundCore_stack dispatch]
    exact roundCoreBelow mem (roundCoreOffset op) (pointCoreFrameBytes op) (by cases op <;> decide)
  · rw [regs.2.1]
    exact roundCoreRead mem 720 128 (by decide)
  · intro add
    rw [regs.2.2 add]
    exact roundCoreRead mem 976 128 (by decide)

theorem pointRoundCoreFrame {op base auth s} (mem : PointRoundCoreStack op auth s)
    (dispatch : CallerPointRoundDispatch op base auth s) (live : s.ms = none)
    (coeff : PointRoundCoefficient op base auth s)
    (linked : PointFieldLinked op (base + roundTargetOffset op) auth (roundCallEntry op s))
    (linkedOperands : PointFieldLinked op (base + roundTargetOffset op) auth (pointOperands op (roundCallEntry op s))) :
    PointFieldWindows op (base + roundTargetOffset op) auth (pointOperands op (roundCallEntry op s)) := by
  let called := roundCallEntry op s
  let operands := pointOperands op called
  let entry := pointRoundCoreEntry mem dispatch live linked
  let plan := pointCoreEntry_fromMemory entry
  have stack : operands.regs.get .rsp = pointRoundStackFloor s + BitVec.ofNat 64 (roundCoreOffset op) :=
    plan.stack.trans (callerRoundCore_stack dispatch)
  have dest : operands.regs.get .rbx = pointRoundStackFloor s + BitVec.ofNat 64 (roundResultOffset op) :=
    plan.output.trans ((callerRoundCore_arguments dispatch live).1)
  have scratchBase : operands.regs.get .rsp - 80#64 =
      pointRoundStackFloor s + BitVec.ofNat 64 (roundCoreOffset op - 80) := by
    rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    cases op <;> rfl
  refine ⟨linkedOperands, stack.symm ▸ roundCoreRead mem (roundCoreOffset op) (coreLocalBytes op) (by cases op <;> decide),
    stack.symm ▸ roundCoreBelow mem (roundCoreOffset op) (coreLocalBytes op) (by cases op <;> decide),
    scratchBase.symm ▸ roundCoreRead mem (roundCoreOffset op - 80) 80 (by cases op <;> decide),
    scratchBase.symm ▸ roundCoreBelow mem (roundCoreOffset op - 80) 80 (by cases op <;> decide),
    dest.symm ▸ roundCoreRead mem (roundResultOffset op) 128 (by cases op <;> decide),
    dest.symm ▸ mem.result,
    ?_, coeff.bytes, ?_, ?_⟩
  · rw [dest, stack, BitVec.add_assoc]
    cases op <;> rfl
  · intro add
    subst op
    rw [scratchBase]
    change SpanOutside _ (pointRoundStackFloor s + 0#64)
    simpa only [BitVec.add_zero] using coeff.scratch rfl
  · intro add j
    subst op
    have linkBase : operands.regs.get .rsp - 8#64 = pointRoundStackFloor s + 72#64 := by
      rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [show operands.regs.get .rsp - 8#64 = _ from linkBase]
    exact coeff.link rfl j

structure CallerRoundCoreProof (windows : Bool) (root : Val) (auth : Authority) (op : PointOperation) (s : Cpu) : Prop where
  core : PointCoreCallerRun windows root auth op (roundCallEntry op s)
  trace : LinkedPath windows root auth s (pointReturned op (roundCallEntry op s))
  rsp : (pointReturned op (roundCallEntry op s)).regs.get .rsp = s.regs.get .rsp
  pc : (pointReturned op (roundCallEntry op s)).rip =
    imageBase windows root .pointMul + BitVec.ofNat 64 (roundCallOffset op + 5)
  restores : ∀ i : Fin 6, (pointReturned op (roundCallEntry op s)).regs.get (savedReg i) =
    (roundCallEntry op s).regs.get (savedReg i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pointRoundCore_fromScopedMemory {windows root auth op s}
    (mem : PointRoundCoreStack op auth s) (live : s.ms = none)
    (mulCode : CodeAuthority pointMulImage (imageBase windows root .pointMul) auth)
    (dispatch : CallerPointRoundDispatch op (imageBase windows root .pointMul) auth s)
    (address : imageBase windows root (pointRoutine op) = imageBase windows root .pointMul + roundTargetOffset op)
    (coeff : PointRoundCoefficient op (imageBase windows root .pointMul) auth s)
    (linked : PointFieldLinked op (imageBase windows root (pointRoutine op)) auth (roundCallEntry op s)) :
    CallerRoundCoreProof windows root auth op s := by
  let base := imageBase windows root .pointMul
  let called := roundCallEntry op s
  have linkedCall : PointFieldLinked op (base + roundTargetOffset op) auth called := address ▸ linked
  have input := pointRoundCoreEntry mem dispatch live linkedCall
  have entry : PointCoreEntryMemory op (imageBase windows root (pointRoutine op)) auth called := address.symm ▸ input
  let started := pointCoreEntry_fromMemory entry
  obtain ⟨events, went, _, _⟩ := pointEntry_linkedTracePublic (windows := windows) (base := root) op
    started.entry started.entry rfl rfl rfl rfl (fun _ => rfl) entry.live entry.live
  have nextText : PointFieldLinked op (base + roundTargetOffset op) auth (pointOperands op called) :=
    linkedCall.follow (show LinkedPath windows root auth called (pointOperands op called) from ⟨events, went⟩)
  have frame := pointRoundCoreFrame mem dispatch live coeff linkedCall nextText
  have target : canonical (called.mem.readSize .q (called.regs.get .rsp)) = true := by
    rw [show called.mem.readSize .q (called.regs.get .rsp) = _ from dispatch.link]
    exact (mulCode.code (roundCallOffset op + 5) (by cases op <;> decide +kernel)).1
  have restore : ∀ j < 56, canonical (called.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (called.regs.get .rsp - 48#64 + BitVec.ofNat 64 j) := by
    have baseStack : called.regs.get .rsp - 48#64 = pointRoundStackFloor s + 664#64 := by
      rw [show called.regs.get .rsp = _ from dispatch.stack, BitVec.sub_sub, pointRoundStackFloor,
        BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [baseStack]
    exact roundCoreRead mem 664 56 (by decide)
  have frameAtEntry : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth (pointOperands op called) :=
    address.symm ▸ frame
  have core := callerPointCore_fromMemory entry frameAtEntry target restore
  obtain ⟨observations, posted, _⟩ := mulRoundCall_linkedTracePublic (windows := windows) (base := root) op
    dispatch.args dispatch.args dispatch.native dispatch.native live live rfl rfl
  have path := (show LinkedPath windows root auth s called from ⟨observations, posted⟩).trans core.trace
  have stack : (pointReturned op called).regs.get .rsp = s.regs.get .rsp := by
    rw [core.stack, show called.regs.get .rsp = _ from dispatch.stack, BitVec.sub_add_cancel]
  exact ⟨core, path, stack, core.pc.trans dispatch.link, callerPointCore_restores entry frameAtEntry core⟩

theorem pointRoundCore_fromMemory {windows root auth op s}
    (mem : PointRoundStack auth s) (live : s.ms = none)
    (mulCode : CodeAuthority pointMulImage (imageBase windows root .pointMul) auth)
    (dispatch : CallerPointRoundDispatch op (imageBase windows root .pointMul) auth s)
    (address : imageBase windows root (pointRoutine op) = imageBase windows root .pointMul + roundTargetOffset op)
    (coeff : PointRoundCoefficient op (imageBase windows root .pointMul) auth s)
    (linked : PointFieldLinked op (imageBase windows root (pointRoutine op)) auth (roundCallEntry op s)) :
    CallerRoundCoreProof windows root auth op s :=
  pointRoundCore_fromScopedMemory (mem.core op) live mulCode dispatch address coeff linked

end Crypto.Ed25519.PublicKey.X86_64
