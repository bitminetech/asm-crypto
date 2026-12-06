import Proofs.Ed25519PublicKey.ARM64PowerExecution
import Proofs.Ed25519PublicKey.ARM64EncodeFinish

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (Replay routineImage decodeAt checkStraightLine fragment_replay localInstruction checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

def freezeProgram := routineImage Ed25519PublicKeyImage.ARM64.fe_freeze
def freezeOps := Crypto.Ed25519.Freeze.ARM64.program

theorem freeze_replays (base : Word) (s : Arm64.State) (ready : Crypto.Ed25519.Freeze.ARM64.Operands s)
    (pc : s.pc = base) (live : s.status = .Running) (text : (freezeProgram base).CodeLoaded s.mem) :
    ∃ ev, Replay (freezeProgram base) s freezeOps ev (runDecoded freezeOps s) := by
  have eq : freezeProgram base = Crypto.Ed25519.Freeze.ARM64.image base :=
    congrArg (fun bytes => routineImage bytes base) fieldImages_checked.2.2.2
  rw [eq] at text ⊢
  exact Crypto.Ed25519.Freeze.ARM64.native_trace pc live text ready

def EncodePath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (encodeProgram base) s code events out ∧ code.all localInstruction = true

theorem EncodePath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (check : checkStraightLine encodeProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (text : (encodeProgram base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) : EncodePath base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay check pc text live
  exact ⟨code, events, ran, checkStraightLine_permitted check⟩

theorem EncodePath.keepCode {base : Word} {s t : Arm64.State} (path : EncodePath base s t)
    (text : (encodeProgram base).CodeLoaded s.mem) : (encodeProgram base).CodeLoaded t.mem := by
  obtain ⟨_, _, ran, shape⟩ := path
  exact ran.keeps_code shape text

theorem EncodePath.trans {base : Word} {s t u : Arm64.State} (left : EncodePath base s t)
    (right : EncodePath base t u) : EncodePath base s u := by
  obtain ⟨a, e, ar, aa⟩ := left
  obtain ⟨b, f, br, ba⟩ := right
  exact ⟨a ++ b, e ++ f, ar.append br, by simp [aa, ba]⟩

structure EncodeCall (where_ : Nat) (target : Word) (args : List Arm64.Instr) (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (where_ - 4 * args.length)
  text : (encodeProgram base).CodeLoaded s.mem
  site : (runDecoded args s).pc = base + BitVec.ofNat 64 where_
  live : (runDecoded args s).status = .Running

def encodeCallEntry (where_ : Nat) (target : Word) (args : List Arm64.Instr) (s : Arm64.State) :=
  linkedBranch (runDecoded args s) (target - BitVec.ofNat 64 where_)

structure EncodeCallExecution (where_ : Nat) (target : Word) (args : List Arm64.Instr) (base : Word) (s : Arm64.State) : Prop where
  prepare : EncodePath base s (runDecoded args s)
  entry : BranchPath encodeProgram base (runDecoded args s) (target - BitVec.ofNat 64 where_)
  pc : (encodeCallEntry where_ target args s).pc = base + target
  live : (encodeCallEntry where_ target args s).status = .Running

theorem encodeLinked_replays (where_ : Nat) (target : Word) (args : List Arm64.Instr) (base : Word) (s : Arm64.State)
    (layout : EncodeCall where_ target args base s) (fit : where_ < 2^64)
    (linear : checkStraightLine encodeProgram (where_ - 4 * args.length) args = true)
    (branch : decodeAt encodeProgram where_ = some (.bl (target - BitVec.ofNat 64 where_))) :
    EncodeCallExecution where_ target args base s := by
  have before := EncodePath.fragment linear layout.pc layout.text layout.live
  have call := linkedBranch_replays Ed25519PublicKeyImage.ARM64.point_encode base (runDecoded args s) where_
    (target - BitVec.ofNat 64 where_) fit branch layout.site (before.keepCode layout.text) layout.live
  have result := linkedBranch_effect (runDecoded args s) (target - BitVec.ofNat 64 where_)
  have pc : (encodeCallEntry where_ target args s).pc = base + target := by
    rw [show (encodeCallEntry where_ target args s).pc = _ from result.target, layout.site, BitVec.add_assoc]
    congr 1
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  exact ⟨before, call, pc, result.status.trans layout.live⟩

def encSaved (s : Arm64.State) := runDecoded encodeSave s
def encPowerEntry (s : Arm64.State) := encodeCallEntry 52 976#64 encodePowerArgs (encSaved s)
def encPowered (base : Word) (s : Arm64.State) := powerReturned (base + 976#64) (encPowerEntry s)
def encXEntry (base : Word) (s : Arm64.State) := encodeCallEntry 68 1296#64 encodeXArgs (encPowered base s)
def encX (base : Word) (s : Arm64.State) := runDecoded (fieldOperations .mul) (encXEntry base s)
def encYEntry (base : Word) (s : Arm64.State) := encodeCallEntry 84 1296#64 encodeYArgs (encX base s)
def encY (base : Word) (s : Arm64.State) := runDecoded (fieldOperations .mul) (encYEntry base s)
def encFreezeXEntry (base : Word) (s : Arm64.State) := encodeCallEntry 96 1168#64 (encodeFreezeArgs 32#12) (encY base s)
def encCanonX (base : Word) (s : Arm64.State) := runDecoded freezeOps (encFreezeXEntry base s)
def encFreezeYEntry (base : Word) (s : Arm64.State) := encodeCallEntry 108 1168#64 (encodeFreezeArgs 64#12) (encCanonX base s)
def encCanonY (base : Word) (s : Arm64.State) := runDecoded freezeOps (encFreezeYEntry base s)
def encodeStored (base : Word) (s : Arm64.State) := encodedPointStored (encCanonY base s)
def encodeReturned (base : Word) (s : Arm64.State) := runDecoded encodeRestore (encodeStored base s)

structure PointEncodePlacement (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  text : (encodeProgram base).CodeLoaded s.mem
  saveLive : (encSaved s).status = .Running
  powLink : EncodeCall 52 976#64 encodePowerArgs base (encSaved s)
  power : PowerPlacement (base + 976#64) (encPowerEntry s)
  xLink : EncodeCall 68 1296#64 encodeXArgs base (encPowered base s)
  xMul : FieldAccess .mul (encXEntry base s)
  xText : (fieldProgram .mul (base + 1296#64)).CodeLoaded (encXEntry base s).mem
  yLink : EncodeCall 84 1296#64 encodeYArgs base (encX base s)
  yMul : FieldAccess .mul (encYEntry base s)
  yText : (fieldProgram .mul (base + 1296#64)).CodeLoaded (encYEntry base s).mem
  freezeX : EncodeCall 96 1168#64 (encodeFreezeArgs 32#12) base (encY base s)
  freezeXText : (freezeProgram (base + 1168#64)).CodeLoaded (encFreezeXEntry base s).mem
  freezeXAccess : Crypto.Ed25519.Freeze.ARM64.Operands (encFreezeXEntry base s)
  freezeY : EncodeCall 108 1168#64 (encodeFreezeArgs 64#12) base (encCanonX base s)
  freezeYText : (freezeProgram (base + 1168#64)).CodeLoaded (encFreezeYEntry base s).mem
  freezeYAccess : Crypto.Ed25519.Freeze.ARM64.Operands (encFreezeYEntry base s)
  finish : EncodeFinishAccess (encCanonY base s)
  finishPC : (encCanonY base s).pc = base + 112#64
  finishText : (encodeProgram base).CodeLoaded (encCanonY base s).mem
  finishLive : (encCanonY base s).status = .Running
  returned : (encodeReturned base s).status = .Running

structure PointEncodeExecution (base : Word) (s : Arm64.State) : Prop where
  save : EncodePath base s (encSaved s)
  powLink : EncodeCallExecution 52 976#64 encodePowerArgs base (encSaved s)
  power : PowerExecution (base + 976#64) (encPowerEntry s)
  xLink : EncodeCallExecution 68 1296#64 encodeXArgs base (encPowered base s)
  xMul : ∃ ev, Replay (fieldProgram .mul (base + 1296#64)) (encXEntry base s) (fieldOperations .mul) ev (encX base s)
  yLink : EncodeCallExecution 84 1296#64 encodeYArgs base (encX base s)
  yMul : ∃ ev, Replay (fieldProgram .mul (base + 1296#64)) (encYEntry base s) (fieldOperations .mul) ev (encY base s)
  freezeX : EncodeCallExecution 96 1168#64 (encodeFreezeArgs 32#12) base (encY base s)
  xFrozen : ∃ ev, Replay (freezeProgram (base + 1168#64)) (encFreezeXEntry base s) freezeOps ev (encCanonX base s)
  freezeY : EncodeCallExecution 108 1168#64 (encodeFreezeArgs 64#12) base (encCanonX base s)
  yFrozen : ∃ ev, Replay (freezeProgram (base + 1168#64)) (encFreezeYEntry base s) freezeOps ev (encCanonY base s)
  complete : EncodePath base (encCanonY base s) (encodeReturned base s)

attribute [local irreducible] runDecoded powerReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointEncode_replays (base : Word) (s : Arm64.State) (p : PointEncodePlacement base s) : PointEncodeExecution base s := by
  have d := encode_decodes
  have saved : EncodePath base s (encSaved s) := EncodePath.fragment d.1 (by simpa using p.pc) p.text p.saveLive
  have pow := encodeLinked_replays 52 976#64 encodePowerArgs base (encSaved s)
    p.powLink (by decide) d.2.1 d.2.2.1
  have powered := power_replays (base + 976#64) (encPowerEntry s) p.power
  have x := encodeLinked_replays 68 1296#64 encodeXArgs base (encPowered base s)
    p.xLink (by decide) d.2.2.2.1 d.2.2.2.2.1
  have xRun := field_replays .mul (base + 1296#64) (encXEntry base s) p.xMul x.pc x.live p.xText
  have y := encodeLinked_replays 84 1296#64 encodeYArgs base (encX base s)
    p.yLink (by decide) d.2.2.2.2.2.1 d.2.2.2.2.2.2.1
  have yRun := field_replays .mul (base + 1296#64) (encYEntry base s) p.yMul y.pc y.live p.yText
  have fx := encodeLinked_replays 96 1168#64 (encodeFreezeArgs 32#12) base (encY base s)
    p.freezeX (by decide) d.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.1
  have freezeX := freeze_replays (base + 1168#64) (encFreezeXEntry base s)
    p.freezeXAccess fx.pc fx.live p.freezeXText
  have fy := encodeLinked_replays 108 1168#64 (encodeFreezeArgs 64#12) base (encCanonX base s)
    p.freezeY (by decide) d.2.2.2.2.2.2.2.2.2.1 d.2.2.2.2.2.2.2.2.2.2.1
  have freezeY := freeze_replays (base + 1168#64) (encFreezeYEntry base s)
    p.freezeYAccess fy.pc fy.live p.freezeYText
  have out := encodeFinish_effect (encCanonY base s) p.finish
  have written := EncodePath.fragment d.2.2.2.2.2.2.2.2.2.2.2.1 p.finishPC p.finishText (out.status.trans p.finishLive)
  have endPC : (encodeStored base s).pc = base + 136#64 := by
    rw [show (encodeStored base s).pc = _ from out.pc, p.finishPC, BitVec.add_assoc]
    rfl
  have ret := EncodePath.fragment d.2.2.2.2.2.2.2.2.2.2.2.2 endPC (written.keepCode p.finishText) p.returned
  exact ⟨saved, pow, powered, x, xRun, y, yRun, fx, freezeX, fy, freezeY, written.trans ret⟩

end Crypto.Ed25519.PublicKey.ARM64
