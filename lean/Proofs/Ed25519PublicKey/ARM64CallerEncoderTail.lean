import Proofs.Ed25519PublicKey.ARM64CallerPowerFinish
import Proofs.Ed25519PublicKey.ARM64EncoderArithmeticGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)

theorem encoderAddress (root : Word) (off : Nat) :
    root - 480#64 + BitVec.ofNat 64 off = pointStackAddress root (1024 + off) := by
  unfold pointStackAddress
  rw [show 1504#64 = 480#64 + 1024#64 from rfl, ← BitVec.sub_sub, BitVec.ofNat_add,
    ← BitVec.add_assoc, show BitVec.ofNat 64 1024 = 1024#64 from rfl, BitVec.sub_add_cancel]

private theorem encodePointAddr (root : Word) (off : Nat) :
    root - 224#64 + BitVec.ofNat 64 off = pointStackAddress root (1280 + off) := by
  unfold pointStackAddress
  rw [show 1504#64 = 224#64 + 1280#64 from rfl, ← BitVec.sub_sub, BitVec.ofNat_add,
    ← BitVec.add_assoc, show BitVec.ofNat 64 1280 = 1280#64 from rfl, BitVec.sub_add_cancel]

structure EncoderTailState (root base dst : Word) (s : Arm64.State) (pc : Nat) : Prop where
  stack : s.sp = root - 480#64
  destination : s.readReg64 .x19 = dst
  input : s.readReg64 .x20 = root - 224#64
  entry : s.pc = base + BitVec.ofNat 64 pc
  live : s.status = .Running
  rights : PointStackGrants root s
  outputRights : ∀ i : Fin 4, s.mem.canWrite (dst + BitVec.ofNat 64 (i.val * 8)) 8 = true
  code : (encodeProgram base).CodeLoaded s.mem
  fieldCode : (fieldProgram .mul (base + 1296#64)).CodeLoaded s.mem
  freezeCode : (freezeProgram (base + 1168#64)).CodeLoaded s.mem
  available : 1504 ≤ root.toNat
  aligned : root &&& 15#64 = 0#64

theorem transportEncoderTail {root base dst s t pc next} (old : EncoderTailState root base dst s pc)
    (path : LinkedPath s t) (after : EncodeAfterCall s t) (entry : t.pc = base + BitVec.ofNat 64 next)
    (live : t.status = .Running) : EncoderTailState root base dst t next := by
  obtain ⟨e, ran⟩ := path
  exact ⟨after.stack.trans old.stack, after.outputPtr.trans old.destination, after.pointPtr.trans old.input,
    entry, live, old.rights.transport ⟨e, ran⟩, fun i => ran.keepsWritable _ _ (old.outputRights i),
    ran.keepsCode old.code, ran.keepsCode old.fieldCode, ran.keepsCode old.freezeCode, old.available, old.aligned⟩

theorem callerEncoderAfterPower {windows : Bool} {base : Word} {s : Arm64.State}
    (entry : CallerEncodeEntry windows base s) (power : CallerEncodePowerEntry windows base s)
    (finish : CallerPowerFinish windows base s) (call : PublicKeyEntryCall windows base s)
    (encCode : (encodeProgram (base + 3792#64)).CodeLoaded s.mem)
    (mulCode : (fieldProgram .mul (base + 3792#64 + 1296#64)).CodeLoaded s.mem)
    (freezeCode : (freezeProgram (base + 3792#64 + 1168#64)).CodeLoaded s.mem)
    (outputRights : ∀ i : Fin 4, s.mem.canWrite
      ((publicKeyEncodeEntry windows s).readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true) :
    EncoderTailState s.sp (base + 3792#64) ((publicKeyEncodeEntry windows s).readReg64 .x0)
      (encPowered (base + 3792#64) (publicKeyEncodeEntry windows s)) 56 := by
  let enc := publicKeyEncodeEntry windows s
  have args := encPowerEntry_arguments enc power.encoderFrame
  obtain ⟨events, ran⟩ := finish.path
  have path : LinkedPath s (encPowered (base + 3792#64) enc) := ⟨events, ran⟩
  have rootRights : PointStackGrants s.sp s := by
    intro off fits
    have rights := publicKey_stackGrants windows s call.available call.read call.stable call.write off 8 fits
    cases windows <;> exact rights
  exact ⟨finish.abi.stack.trans power.entryStack, (finish.abi.registers 2).trans args.2.2.2.1,
    (finish.abi.registers 3).trans (args.2.2.2.2.1.trans entry.pointPtr), finish.abi.returns.trans power.returnPC,
    finish.abi.status.trans power.live, rootRights.transport path, fun i => ran.keepsWritable _ _ (outputRights i),
    ran.keepsCode encCode, ran.keepsCode mulCode, ran.keepsCode freezeCode, call.available, beq_iff_eq.mp call.aligned⟩

private theorem encodeTailMulAccess {root base dst s entry} {pc : Nat} (call : EncoderTailState root base dst s pc)
    (out source : Nat) (outFits : 1056 + out ≤ 1504) (sourceFits : 1312 + source ≤ 1504)
    (args : EncodeCallGeometry s entry (s.sp + BitVec.ofNat 64 out) (s.readReg64 .x20 + BitVec.ofNat 64 source) s.sp) :
    FieldAccess .mul entry := by
  have stack := args.stack.trans call.stack
  have rd : PointStackGrants root entry := by
    intro off fits
    change entry.mem.canRead _ _ = true ∧ entry.mem.canWrite _ _ = true
    rw [args.memory]
    exact call.rights off fits
  have dstAt := args.destination.trans ((congrArg (· + BitVec.ofNat 64 out) call.stack).trans (encoderAddress root out))
  have srcAt := args.source.trans ((congrArg (· + BitVec.ofNat 64 source) call.input).trans (encodePointAddr root source))
  have otherAt : entry.readReg64 .x2 = pointStackAddress root 1024 := by
    rw [args.other, call.stack]
    simpa using encoderAddress root 0
  have rhs : ∀ i : Fin 4, entry.mem.canRead (entry.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [otherAt]
    exact pointField_readFromStack rd 1024 (by decide)
  apply pointFieldAccess_fromStack rd (1024 + out) (1280 + source) (by omega) (by omega) dstAt srcAt rhs
  intro _
  refine ⟨960, by decide, ?_, ?_⟩
  · rw [stack]
    simpa using encoderAddress root 0
  · unfold Arm64.State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (subAligned root 480 (by have := call.available; omega) (by decide) call.aligned)

structure EncoderMulStage (root base dst : Word) (s : Arm64.State) (site : Nat) (args : List Arm64.Instr) : Prop where
  link : EncodeCall site 1296#64 args base s
  access : FieldAccess .mul (encodeCallEntry site 1296#64 args s)
  text : (fieldProgram .mul (base + 1296#64)).CodeLoaded (encodeCallEntry site 1296#64 args s).mem
  next : EncoderTailState root base dst (runDecoded (fieldOperations .mul) (encodeCallEntry site 1296#64 args s)) (site + 4)
  path : LinkedPath s (runDecoded (fieldOperations .mul) (encodeCallEntry site 1296#64 args s))

set_option maxRecDepth 8192 in
theorem encoderMulStage {root base dst : Word} {s : Arm64.State} {site : Nat} {instructions : List Arm64.Instr}
    (call : EncoderTailState root base dst s (site - 4 * instructions.length))
    (fits : site < 2^64) (decode : checkStraightLine encodeProgram (site - 4 * instructions.length) instructions = true)
    (target : decodeAt encodeProgram site = some (.bl (1296#64 - BitVec.ofNat 64 site)))
    (sitePC : (runDecoded instructions s).pc = base + BitVec.ofNat 64 site)
    (siteLive : (runDecoded instructions s).status = .Running)
    (out input : Nat) (outFits : 1056 + out ≤ 1504) (inputFits : 1312 + input ≤ 1504)
    (geometry : EncodeCallGeometry s (encodeCallEntry site 1296#64 instructions s)
      (s.sp + BitVec.ofNat 64 out) (s.readReg64 .x20 + BitVec.ofNat 64 input) s.sp) :
    EncoderMulStage root base dst s site instructions := by
  let args := runDecoded instructions s
  let entry := encodeCallEntry site 1296#64 instructions s
  let delta := 1296#64 - BitVec.ofNat 64 site
  have link : EncodeCall site 1296#64 instructions base s := ⟨call.entry, call.code, sitePC, siteLive⟩
  have actual := encodeLinked_replays site 1296#64 instructions base s link fits decode target
  have forms : [Arm64.Instr.bl delta].all linkedInstruction = true := by simp [linkedInstruction, linkedControl]
  have prefixPath : LinkedPath s entry := actual.prepare.linked.trans (LinkedPath.from actual.entry forms)
  obtain ⟨events, ran⟩ := prefixPath
  have code := ran.keepsCode call.fieldCode
  have ops := encodeTailMulAccess call out input outFits inputFits geometry
  have body := field_replays .mul (base + 1296#64) entry ops actual.pc actual.live code
  have bodyPath : LinkedPath entry (runDecoded (fieldOperations .mul) entry) := by
    obtain ⟨_, replay⟩ := body
    have allowed : (fieldOperations .mul).all linkedInstruction = true := by decide +kernel
    exact LinkedPath.from replay allowed
  have path := (show LinkedPath s entry from ⟨events, ran⟩).trans bodyPath
  have result := field_result .mul entry ops
  have returnPC := result.returned.trans (linkedBranch_effect args delta).link
  have pc : (runDecoded (fieldOperations .mul) entry).pc = base + BitVec.ofNat 64 (site + 4) := by
    rw [returnPC, sitePC, BitVec.ofNat_add, BitVec.add_assoc]
  exact ⟨link, ops, code, transportEncoderTail call path (geometry.mul ops) pc (result.status.trans actual.live), path⟩

private theorem encoderMulArgsClock (s : Arm64.State) :
    (runDecoded encodeXArgs s).pc = s.pc + 12#64 ∧ (runDecoded encodeXArgs s).status = s.status ∧
    (runDecoded encodeYArgs s).pc = s.pc + 12#64 ∧ (runDecoded encodeYArgs s).status = s.status := by
  have p : s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64 := by
    rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
    rfl
  exact ⟨p, rfl, p, rfl⟩

attribute [local irreducible] encPowered encX encY encCanonX encCanonY

set_option maxRecDepth 3072 in
theorem encoderX_fromCaller {root base dst : Word} {s : Arm64.State} (call : EncoderTailState root base dst (encPowered base s) 56) :
    EncoderMulStage root base dst (encPowered base s) 68 encodeXArgs := by
  have args := encoderMulArgsClock (encPowered base s)
  have pc : (runDecoded encodeXArgs (encPowered base s)).pc = base + 68#64 := by
    rw [args.1, call.entry, BitVec.add_assoc]
    rfl
  have geometry := encXEntry_geometry base s
  apply encoderMulStage call (by decide) encode_decodes.2.2.2.1 encode_decodes.2.2.2.2.1 pc
    (args.2.1.trans call.live) 32 0 (by decide) (by decide)
  exact ⟨geometry.destination, geometry.source.trans (BitVec.add_zero _).symm, geometry.other,
    geometry.resultPointer, geometry.pointPointer, geometry.stack, geometry.memory⟩

set_option maxRecDepth 3072 in
theorem encoderY_fromCaller {root base dst : Word} {s : Arm64.State} (call : EncoderTailState root base dst (encX base s) 72) :
    EncoderMulStage root base dst (encX base s) 84 encodeYArgs := by
  have args := encoderMulArgsClock (encX base s)
  have pc : (runDecoded encodeYArgs (encX base s)).pc = base + 84#64 := by
    rw [args.2.2.1, call.entry, BitVec.add_assoc]
    rfl
  exact encoderMulStage call (by decide) encode_decodes.2.2.2.2.2.1 encode_decodes.2.2.2.2.2.2.1 pc
    (args.2.2.2.trans call.live) 64 32 (by decide) (by decide) (encYEntry_geometry base s)

end Crypto.Ed25519.PublicKey.ARM64
