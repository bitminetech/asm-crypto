import Proofs.Ed25519PublicKey.X86CallerPointSnapshotReference
import Proofs.Ed25519PublicKey.X86CallerPointRound

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.ARM64.Imported (address_delta)

private def snapshotsAuthority (auth : Authority) (s : Cpu) : Authority :=
  {auth with writable := fun p => auth.writable p ∧ (p - pointRoundStackFloor s).toNat < 720}

private theorem snapshotsCode {auth s image base} (source : CodeAuthority image base auth) :
    CodeAuthority image base (snapshotsAuthority auth s) :=
  ⟨source.code, fun p x w => source.separate p x w.1⟩

private theorem snapshotsOffset (windows : Bool) (root : Val) (op : PointOperation) :
    imageBase windows root (pointRoutine op) = imageBase windows root .pointMul + roundTargetOffset op := by
  cases windows <;> cases op <;> simp [imageBase, x86Profile, routineExtent, pointRoutine, roundTargetOffset, BitVec.add_assoc]

private theorem snapshotsPush {auth s} (mem : PointRoundStack auth s) :
    FieldWriteBytes (snapshotsAuthority auth s) (s.regs.get .rsp - 8#64) 8 := by
  have pushBase : s.regs.get .rsp - 8#64 = pointRoundStackFloor s + BitVec.ofNat 64 712 := by
    simp only [pointRoundStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  intro j fit
  rw [pushBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  have permission := mem.write (712 + j) (by omega)
  refine ⟨permission.1, permission.2, ?_⟩
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem snapshotsCore {auth s} (mem : PointRoundStack auth s) :
    ∀ j < 720, canonical (pointRoundStackFloor s + BitVec.ofNat 64 j) = true ∧
      (snapshotsAuthority auth s).writable (pointRoundStackFloor s + BitVec.ofNat 64 j) := by
  intro j fit
  have permission := mem.write j (by omega)
  refine ⟨permission.1, permission.2, ?_⟩
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fit

structure CallerPointSnapshots (op : PointOperation) (s : Cpu) : Prop where
  callLive : (roundCallEntry op s).ms = none
  targetStack : (pointTarget op (roundCallEntry op s)).regs.get .rsp =
    pointRoundStackFloor s + BitVec.ofNat 64 (roundCoreOffset op)
  leftPtr : (pointTarget op (roundCallEntry op s)).regs.get .rsi = s.regs.get .rsp
  rightPtr : op = .addition → (pointLeft op (roundCallEntry op s)).regs.get .rdx = s.regs.get .rsp + 256#64
  leftStack : (pointLeft op (roundCallEntry op s)).regs.get .rsp =
    (pointTarget op (roundCallEntry op s)).regs.get .rsp
  targetLive : (pointTarget op (roundCallEntry op s)).ms = none
  leftLive : (pointLeft op (roundCallEntry op s)).ms = none
  keepsSource : ∀ p, 720 ≤ (p - pointRoundStackFloor s).toNat →
    (pointTarget op (roundCallEntry op s)).mem.read p = s.mem.read p
  keepsRight : ∀ p, 720 ≤ (p - pointRoundStackFloor s).toNat →
    (pointLeft op (roundCallEntry op s)).mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem callerSnapshots_fromMemory {windows root auth op s}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + BitVec.ofNat 64 (roundArgumentOffset op)) :
    CallerPointSnapshots op s := by
  let scope := snapshotsAuthority auth s
  let address := imageBase windows root (pointRoutine op)
  let called := roundCallEntry op s
  have offset := snapshotsOffset windows root op
  have target : canonical (imageBase windows root .pointMul + roundTargetOffset op) = true := by
    rw [← offset]
    simpa only [BitVec.add_zero] using ((images.cores op).code.code 0 (by cases op <;> decide +kernel)).1
  have dispatch := callerRoundPointDispatch_fromMemory (snapshotsCode (s := s) images.pointCode)
    images.pointText pc live (snapshotsPush mem) target
  obtain ⟨events, trace, _⟩ := mulRoundCall_linkedTracePublic (windows := windows) (base := root) op
    dispatch.args dispatch.args dispatch.native dispatch.native live live rfl rfl
  have path : LinkedPath windows root scope s called := ⟨events, trace⟩
  have text := trace.keepsText (images.cores op).text (snapshotsCode (s := s) (images.cores op).code)
  have args := callerRoundCore_arguments dispatch live
  have frame := callerRoundCore_stack dispatch
  have grants : PointCoreEntryMemory op address scope called := by
    refine ⟨text, snapshotsCode (images.cores op).code, dispatch.pc.trans offset.symm, dispatch.native.live, ?_, ?_, ?_⟩
    · intro j fit
      rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact snapshotsCore mem (roundCoreOffset op + j) (by cases op <;> simp [roundCoreOffset, pointCoreFrameBytes] at * <;> omega)
    · rw [args.2.1]
      exact roundRead mem 720 128 (by decide)
    · intro add
      rw [args.2.2 add]
      exact roundRead mem 976 128 (by decide)
  let plan := pointCoreEntry_fromMemory grants
  let saved := pointSaved op called
  let targetState := pointTarget op called
  have savedPath : LinkedPath windows root scope called saved :=
    ⟨_, LinkedReplay.fromScalar (pointFetch windows root op) (scalarAccessTrace plan.entry.save)⟩
  have movePath : LinkedPath windows root scope saved targetState :=
    ⟨_, LinkedReplay.fromScalar (pointFetch windows root op) (scalarAccessTrace plan.entry.setup)⟩
  have first : LinkedPath windows root scope s targetState := path.trans (savedPath.trans movePath)
  have leftObs : LinkedPath windows root scope targetState (pointLeft op called) :=
    ⟨_, LinkedReplay.fromScalar (pointFetch windows root op) (scalarAccessTrace plan.entry.left)⟩
  have whole := first.trans leftObs
  have ranSave := pointSaved_control op called grants.live
  have ranMove := pointTarget_control saved ranSave.2.2.2.2.2
  have sp : targetState.regs.get .rsp = pointRoundStackFloor s + BitVec.ofNat 64 (roundCoreOffset op) :=
    ranMove.2.1.trans (ranSave.2.1.trans frame)
  have readStart : pointRoundStackFloor s + 720#64 = s.regs.get .rsp := by
    rw [pointRoundStackFloor, BitVec.sub_add_cancel]
  have leftPtr : targetState.regs.get .rsi = s.regs.get .rsp :=
    ranMove.2.2.2.1.trans (ranSave.2.2.2.1.trans (args.2.1.trans readStart))
  have leftStack := snapshotWords_keepsRegister targetState .rsi 0 ranMove.2.2.2.2.2 .rsp (by decide) 16
  have rightReg := snapshotWords_keepsRegister targetState .rsi 0 ranMove.2.2.2.2.2 .rdx (by decide) 16
  have rightStart : pointRoundStackFloor s + 976#64 = s.regs.get .rsp + 256#64 := by
    rw [← readStart, BitVec.add_assoc]
    rfl
  have rightPtr (add : op = .addition) : (pointLeft op called).regs.get .rdx = s.regs.get .rsp + 256#64 :=
    rightReg.1.trans (ranMove.2.2.2.2.1.trans (ranSave.2.2.2.2.1.trans ((args.2.2 add).trans rightStart)))
  obtain ⟨_, traceFirst⟩ := first
  obtain ⟨_, traceWhole⟩ := whole
  exact ⟨grants.live, sp, leftPtr, rightPtr, leftStack.1, ranMove.2.2.2.2.2, leftStack.2,
    fun p outside => traceFirst.keepsReadOnly p (fun w => (Nat.not_lt_of_ge outside) w.2),
    fun p outside => traceWhole.keepsReadOnly p (fun w => (Nat.not_lt_of_ge outside) w.2)⟩

end Crypto.Ed25519.PublicKey.X86_64
