import Proofs.Ed25519PublicKey.ARM64CallerEncodePowerEntry
import Proofs.Ed25519PublicKey.ARM64PowerFrameTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Baseline (BorrowScope)
open Crypto.X25519.Invert (exponentWord)

structure PowerLoopText (base : Word) (s : Arm64.State) : Prop where
  code : (powerProgram base).CodeLoaded s.mem
  multiplication : (fieldProgram .mul (base + 320#64)).CodeLoaded s.mem

structure PowerLoopTable (table : Word) (s : Arm64.State) : Prop where
  read : ∀ i : Fin 4, s.mem.canRead (table + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 4, s.mem.read64 (table + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val

theorem PowerLoopTable.transport {scope : BorrowScope} {table : Word} {s t : Arm64.State}
    (code : PowerLoopTable table s) (permissions : ScopedPermissions scope s.mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val)) (path : LinkedPath s t) :
    PowerLoopTable table t := by
  obtain ⟨_, native⟩ := path
  refine ⟨fun i => native.keepsReadable _ _ (code.read i), ?_⟩
  intro i
  refine (read64_eq_of_cells (table + BitVec.ofNat 64 (8 * i.val)) (fun j => ?_)).trans (code.words i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact native.frame_outside_exclusive permissions _ (outside ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩)

structure PowerLoopCaller (root base table : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base + 72#64
  live : s.status = .Running
  stack : s.sp = root - 640#64
  stackFits : 1504 ≤ root.toNat
  stackAligned : root &&& 15#64 = 0#64
  text : PowerLoopText base s
  exponentPtr : s.readReg64 .x21 = table
  exponent : PowerLoopTable table s
  rights : PointStackGrants root s

structure CallerPowerStart (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  front : CallerEncodePowerEntry windows base s
  savedPC : (powerSaved (encPowerEntry (publicKeyEncodeEntry windows s))).pc = base + 3792#64 + 976#64 + 32#64
  savedLive : (powerSaved (encPowerEntry (publicKeyEncodeEntry windows s))).status = .Running
  path : LinkedPath s (powerEntered (encPowerEntry (publicKeyEncodeEntry windows s)))
  loop : PowerLoopCaller s.sp (base + 3792#64 + 976#64) (base + 5864#64)
    (powerEntered (encPowerEntry (publicKeyEncodeEntry windows s)))
  index : (powerEntered (encPowerEntry (publicKeyEncodeEntry windows s))).readReg64 .x20 = 254#64

private theorem powerSaveCursor (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (powerSaved s).pc = s.pc + 32#64 ∧ (powerSaved s).status = s.status := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  refine ⟨?_, rfl⟩
  change s.pc + 28#64 + 4#64 = s.pc + 32#64
  rw [BitVec.add_assoc]
  rfl

private theorem powerSaveExponent (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (powerSaved s).readReg64 .x1 = s.readReg64 .x1 := by
  unfold powerSaved powerSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  rfl

set_option maxRecDepth 8192 in
theorem publicKey_powerStartFromEntry {windows : Bool} {base : Word} {s : Arm64.State} {scope : BorrowScope}
    (call : PublicKeyEntryCall windows base s) (front : CallerEncodePowerEntry windows base s)
    (text : PowerLoopText (base + 3792#64 + 976#64) s)
    (literal : PowerLoopTable (base + 5864#64) s) (permissions : ScopedPermissions scope s.mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (base + 5864#64 + BitVec.ofNat 64 j.val)) :
    CallerPowerStart windows base s := by
  let entry := encPowerEntry (publicKeyEncodeEntry windows s)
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
    ⟨pc, live, stack, call.available, beq_iff_eq.mp call.aligned, ⟨ran.keepsCode text.code, ran.keepsCode text.multiplication⟩,
      exponentPtr, literal.transport permissions outside path, rights⟩, body.2.1⟩

end Crypto.Ed25519.PublicKey.ARM64
