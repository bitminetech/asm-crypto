import Proofs.Ed25519PublicKey.ARM64CallerEncoderTail

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)

structure EncoderFreezeStage (root base dst : Word) (s : Arm64.State) (site : Nat) (off : BitVec 12) : Prop where
  link : EncodeCall site 1168#64 (encodeFreezeArgs off) base s
  access : Crypto.Ed25519.Freeze.ARM64.Operands (encodeCallEntry site 1168#64 (encodeFreezeArgs off) s)
  text : (freezeProgram (base + 1168#64)).CodeLoaded (encodeCallEntry site 1168#64 (encodeFreezeArgs off) s).mem
  next : EncoderTailState root base dst (runDecoded freezeOps (encodeCallEntry site 1168#64 (encodeFreezeArgs off) s)) (site + 4)
  path : LinkedPath s (runDecoded freezeOps (encodeCallEntry site 1168#64 (encodeFreezeArgs off) s))

private theorem freezeArgsClock (s : Arm64.State) (off : BitVec 12) :
    (runDecoded (encodeFreezeArgs off) s).pc = s.pc + 8#64 ∧ (runDecoded (encodeFreezeArgs off) s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 = s.pc + 8#64
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 2048 in
theorem encoderFreezeStage {root base dst : Word} {s : Arm64.State} {site : Nat} {off : BitVec 12}
    (call : EncoderTailState root base dst s (site - 8)) (fits : site < 2^64) (floor : 8 ≤ site)
    (decode : checkStraightLine encodeProgram (site - 8) (encodeFreezeArgs off) = true)
    (target : decodeAt encodeProgram site = some (.bl (1168#64 - BitVec.ofNat 64 site)))
    (localFits : 1056 + off.toNat ≤ 1504)
    (geometry : EncodeCallGeometry s (encodeCallEntry site 1168#64 (encodeFreezeArgs off) s)
      (s.sp + off.zeroExtend 64) (s.sp + off.zeroExtend 64) (s.readReg64 .x2)) :
    EncoderFreezeStage root base dst s site off := by
  let args := runDecoded (encodeFreezeArgs off) s
  let entry := encodeCallEntry site 1168#64 (encodeFreezeArgs off) s
  let delta := 1168#64 - BitVec.ofNat 64 site
  have control := freezeArgsClock s off
  have sitePC : args.pc = base + BitVec.ofNat 64 site := by
    rw [show args.pc = _ from control.1, call.entry, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
      ← BitVec.ofNat_add, Nat.sub_add_cancel floor]
  have siteLive := control.2.trans call.live
  have link : EncodeCall site 1168#64 (encodeFreezeArgs off) base s := ⟨call.entry, call.code, sitePC, siteLive⟩
  have actual := encodeLinked_replays site 1168#64 (encodeFreezeArgs off) base s link fits decode target
  have forms : [Arm64.Instr.bl delta].all linkedInstruction = true := by simp [linkedInstruction, linkedControl]
  have toward : LinkedPath s entry := actual.prepare.linked.trans (LinkedPath.from actual.entry forms)
  have extend : off.zeroExtend 64 = BitVec.ofNat 64 off.toNat := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 off).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have localAddr : s.sp + off.zeroExtend 64 = pointStackAddress root (1024 + off.toNat) := by
    rw [call.stack, extend]
    exact encoderAddress root off.toNat
  have rights := call.rights.transport toward
  have ops : Crypto.Ed25519.Freeze.ARM64.Operands entry :=
    ⟨(geometry.source.trans localAddr).symm ▸ pointField_readFromStack rights _ (by omega),
     (geometry.destination.trans localAddr).symm ▸ pointField_writeFromStack rights _ (by omega)⟩
  obtain ⟨events, ran⟩ := toward
  have text := ran.keepsCode call.freezeCode
  obtain ⟨_, body⟩ := freeze_replays (base + 1168#64) entry ops actual.pc actual.live text
  have allowed : freezeOps.all linkedInstruction = true := by decide +kernel
  have path := (show LinkedPath s entry from ⟨events, ran⟩).trans (LinkedPath.from body allowed)
  have result := Crypto.Ed25519.Freeze.ARM64.serial entry ops
  have returnPC := result.2.1.trans (linkedBranch_effect args delta).link
  have pc : (runDecoded freezeOps entry).pc = base + BitVec.ofNat 64 (site + 4) := by
    rw [show (runDecoded freezeOps entry).pc = args.pc + 4#64 from returnPC, sitePC, BitVec.ofNat_add, BitVec.add_assoc]
  exact ⟨link, ops, text, transportEncoderTail call path (geometry.freeze ops) pc (result.2.2.2.1.trans actual.live), path⟩

end Crypto.Ed25519.PublicKey.ARM64
