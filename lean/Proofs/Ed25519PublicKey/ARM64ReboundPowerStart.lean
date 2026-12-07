import Proofs.Ed25519PublicKey.ARM64PowerStack
import Proofs.Ed25519PublicKey.ARM64ReboundEncodePowerEntry
import Proofs.Ed25519PublicKey.ARM64PowerLoopCore
import Proofs.Ed25519PublicKey.ARM64LinkedPowerPath
import Proofs.Ed25519PublicKey.ARM64PowerFrameTrace

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)

structure RootPowerStart (base : Word) (s multiplied : Arm64.State) : Prop where
  front : RootPowerEntry base s multiplied
  savedPC : (powerSaved (encPowerEntry (rootEncodeEntry multiplied))).pc = base + 3792#64 + 976#64 + 32#64
  savedLive : (powerSaved (encPowerEntry (rootEncodeEntry multiplied))).status = .Running
  path : LinkedPath s (powerEntered (encPowerEntry (rootEncodeEntry multiplied)))
  loop : PowerLoopCaller s.sp (base + 3792#64 + 976#64) (base + 5864#64)
    (powerEntered (encPowerEntry (rootEncodeEntry multiplied)))
  index : (powerEntered (encPowerEntry (rootEncodeEntry multiplied))).readReg64 .x20 = 254#64

private theorem powerSaveCursor (s : Arm64.State) (frame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant s) :
    (powerSaved s).pc = s.pc + 32#64 ∧ (powerSaved s).status = s.status := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, rfl⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  rw [BitVec.add_assoc]
  rfl

private theorem powerSaveExponent (s : Arm64.State) (frame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant s) :
    (powerSaved s).readReg64 .x1 = s.readReg64 .x1 := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  rfl


set_option maxRecDepth 8192 in
theorem reboundPowerStart {base : Word} {s multiplied : Arm64.State} {scope : BorrowScope}
    (front : RootPowerEntry base s multiplied)
    (text : PowerLoopText (base + 3792#64 + 976#64) s)
    (literal : PowerLoopTable (base + 5864#64) s) (permissions : ScopedPermissions scope s.mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (base + 5864#64 + BitVec.ofNat 64 j.val))
    (available : 1504 ≤ s.sp.toNat) (aligned : s.sp &&& 15#64 = 0#64) :
    RootPowerStart base s multiplied := by
  let entry := encPowerEntry (rootEncodeEntry multiplied)
  let saved := powerSaved entry
  let eb := base + 3792#64 + 976#64
  obtain ⟨_, enterRun⟩ := front.path
  have save := powerSaveCursor entry front.seedFrame
  have savedPC := save.1.trans (congrArg (· + 32#64) front.entryPC)
  have savedLive := save.2.trans front.live
  have body := powerSetup_control saved front.seed
  have live := body.1.trans savedLive
  have entryText := enterRun.keepsCode text.code
  have openFrame : PowerPath eb entry saved := PowerPath.fragment power_decodes.1 (by simpa using front.entryPC) entryText savedLive
  have setup := PowerPath.fragment power_decodes.2.1 savedPC (openFrame.keepCode entryText) live
  have path : LinkedPath s (powerEntered entry) := front.path.trans ((openFrame.trans setup).linked)
  obtain ⟨events, ran⟩ := path
  have path : LinkedPath s (powerEntered entry) := ⟨events, ran⟩
  have stack : (powerEntered entry).sp = s.sp - 640#64 := by
    rw [powerEntered_stack entry front.seedFrame, front.entryStack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have pc : (powerEntered entry).pc = eb + 72#64 := by
    rw [show (powerEntered entry).pc = _ from powerSetup_nextPC saved front.seed, savedPC, BitVec.add_assoc]
    rfl
  have exponentPtr : (powerEntered entry).readReg64 .x21 = base + 5864#64 :=
    body.2.2.trans ((powerSaveExponent entry front.seedFrame).trans front.exponent)
  have rights := front.rights.transport ((openFrame.trans setup).linked)
  exact ⟨front, savedPC, savedLive, path,
    ⟨pc, live, stack, available, aligned, ⟨ran.keepsCode text.code, ran.keepsCode text.multiplication⟩,
      exponentPtr, literal.transport permissions outside path, rights⟩, body.2.1⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
