import Proofs.Ed25519PublicKey.ARM64PublicKeyImages
import Proofs.Ed25519PublicKey.ARM64ExpandExecution
import Proofs.Ed25519PublicKey.ARM64PointMulExecution
import Proofs.Ed25519PublicKey.ARM64EncodeReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

def publicKeySaved (s : Arm64.State) := runDecoded publicKeySave s
def publicKeyExpandSite (s : Arm64.State) := runDecoded publicKeyExpandArgs (publicKeySaved s)
def publicKeyExpandEntry (s : Arm64.State) := linkedBranch (publicKeyExpandSite s) (832#64 - 44#64)
def publicKeyExpanded (windows : Bool) (s : Arm64.State) := expandReturned windows (publicKeyExpandEntry s)
def publicKeyMultiplySite (windows : Bool) (s : Arm64.State) :=
  runDecoded publicKeyMultiplyArgs (publicKeyExpanded windows s)
def publicKeyMultiplyEntry (windows : Bool) (s : Arm64.State) :=
  linkedBranch (publicKeyMultiplySite windows s) (2352#64 - 60#64)
def publicKeyMultiplied (windows : Bool) (s : Arm64.State) := mulReturned (publicKeyMultiplyEntry windows s)
def publicKeyEncodeSite (windows : Bool) (s : Arm64.State) := runDecoded publicKeyEncodeArgs (publicKeyMultiplied windows s)
def publicKeyEncodeEntry (windows : Bool) (s : Arm64.State) := linkedBranch (publicKeyEncodeSite windows s) (3760#64 - 72#64)
def publicKeyEncoded (windows : Bool) (base : Word) (s : Arm64.State) :=
  encodeReturned (base + 3760#64) (publicKeyEncodeEntry windows s)
def publicKeyReadyReturn (windows : Bool) (base : Word) (s : Arm64.State) :=
  runDecoded publicKeyStatusCode (publicKeyEncoded windows base s)
def publicKeyReturned (windows : Bool) (base : Word) (s : Arm64.State) :=
  runDecoded publicKeyRestore (publicKeyReadyReturn windows base s)

def PublicKeyPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (publicKeyProgram base) s code events out ∧ code.all localInstruction = true

theorem PublicKeyPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine publicKeyProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (publicKeyProgram base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) : PublicKeyPath base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay checked pc loaded live
  exact ⟨code, events, ran, checkStraightLine_permitted checked⟩

theorem PublicKeyPath.keepCode {base : Word} {s out : Arm64.State} (path : PublicKeyPath base s out)
    (loaded : (publicKeyProgram base).CodeLoaded s.mem) : (publicKeyProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, instructions⟩ := path
  exact ran.keeps_code instructions loaded

theorem PublicKeyPath.trans {base : Word} {s t u : Arm64.State}
    (left : PublicKeyPath base s t) (right : PublicKeyPath base t u) : PublicKeyPath base s u := by
  obtain ⟨a, e, first, aa⟩ := left
  obtain ⟨b, f, next, ba⟩ := right
  exact ⟨a ++ b, e ++ f, first.append next, by simp [aa, ba]⟩

structure PublicKeyPlacement (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  entry : s.pc = base
  text : (publicKeyProgram base).CodeLoaded s.mem
  savePC : (publicKeySaved s).pc = base + 32#64
  saveLive : (publicKeySaved s).status = .Running
  expandSite : (publicKeyExpandSite s).pc = base + 44#64
  expandLive : (publicKeyExpandSite s).status = .Running
  expandText : (expandProgram windows (base + 832#64)).CodeLoaded (publicKeyExpandEntry s).mem
  expand : ExpandPlacement windows (base + 832#64) (publicKeyExpandEntry s)
  expandedPC : (publicKeyExpanded windows s).pc = base + 48#64
  expandedText : (publicKeyProgram base).CodeLoaded (publicKeyExpanded windows s).mem
  mulSite : (publicKeyMultiplySite windows s).pc = base + 60#64
  mulLive : (publicKeyMultiplySite windows s).status = .Running
  mul : PointMulPlacement (base + 2352#64) (publicKeyMultiplyEntry windows s)
  multipliedPC : (publicKeyMultiplied windows s).pc = base + 64#64
  multipliedText : (publicKeyProgram base).CodeLoaded (publicKeyMultiplied windows s).mem
  encodeSite : (publicKeyEncodeSite windows s).pc = base + 72#64
  encodeLive : (publicKeyEncodeSite windows s).status = .Running
  encode : PointEncodePlacement (base + 3760#64) (publicKeyEncodeEntry windows s)
  encodedPC : (publicKeyEncoded windows base s).pc = base + 76#64
  encodedText : (publicKeyProgram base).CodeLoaded (publicKeyEncoded windows base s).mem
  retPC : (publicKeyReadyReturn windows base s).pc = base + 80#64
  retLive : (publicKeyReadyReturn windows base s).status = .Running
  returned : (publicKeyReturned windows base s).status = .Running

structure PublicKeyExecution (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  prepareExpand : PublicKeyPath base s (publicKeyExpandSite s)
  callExpand : BranchPath publicKeyProgram base (publicKeyExpandSite s) (832#64 - 44#64)
  expand : ExpandExecution windows (base + 832#64) (publicKeyExpandEntry s)
  prepareMul : PublicKeyPath base (publicKeyExpanded windows s) (publicKeyMultiplySite windows s)
  callMul : BranchPath publicKeyProgram base (publicKeyMultiplySite windows s) (2352#64 - 60#64)
  multiply : PointMulExecution (base + 2352#64) (publicKeyMultiplyEntry windows s)
  prepareEncode : PublicKeyPath base (publicKeyMultiplied windows s) (publicKeyEncodeSite windows s)
  callEncode : BranchPath publicKeyProgram base (publicKeyEncodeSite windows s) (3760#64 - 72#64)
  encode : PointEncodeExecution (base + 3760#64) (publicKeyEncodeEntry windows s)
  complete : PublicKeyPath base (publicKeyEncoded windows base s) (publicKeyReturned windows base s)

attribute [local irreducible] runDecoded expandReturned mulReturned encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_replays (windows : Bool) (base : Word) (s : Arm64.State)
    (inv : PublicKeyPlacement windows base s) : PublicKeyExecution windows base s := by
  let image := Ed25519PublicKeyImage.ARM64.public_key
  have d := publicKey_decodes
  have save : PublicKeyPath base s (publicKeySaved s) :=
    PublicKeyPath.fragment d.1 (by simpa using inv.entry) inv.text inv.saveLive
  have args := PublicKeyPath.fragment d.2.1 inv.savePC (save.keepCode inv.text) inv.expandLive
  have linkExpand := linkedBranch_replays image base (publicKeyExpandSite s) 44 (832#64 - 44#64)
    (by decide) d.2.2.1 inv.expandSite (args.keepCode (save.keepCode inv.text)) inv.expandLive
  have expandView := linkedBranch_effect (publicKeyExpandSite s) (832#64 - 44#64)
  have expandPC : (publicKeyExpandEntry s).pc = base + 832#64 := by
    rw [show (publicKeyExpandEntry s).pc = _ from expandView.target, inv.expandSite, BitVec.add_assoc]
    rfl
  have expand := expand_replays windows (base + 832#64) (publicKeyExpandEntry s) inv.expand expandPC
    inv.expandText (expandView.status.trans inv.expandLive)
  have mulArgs := PublicKeyPath.fragment d.2.2.2.1 inv.expandedPC inv.expandedText inv.mulLive
  have callMul := linkedBranch_replays image base (publicKeyMultiplySite windows s) 60 (2352#64 - 60#64)
    (by decide) d.2.2.2.2.1 inv.mulSite (mulArgs.keepCode inv.expandedText) inv.mulLive
  have mul := pointMul_replays (base + 2352#64) (publicKeyMultiplyEntry windows s) inv.mul
  have encodeArgs := PublicKeyPath.fragment d.2.2.2.2.2.1 inv.multipliedPC inv.multipliedText inv.encodeLive
  have callEncode := linkedBranch_replays image base (publicKeyEncodeSite windows s) 72 (3760#64 - 72#64)
    (by decide) d.2.2.2.2.2.2.1 inv.encodeSite (encodeArgs.keepCode inv.multipliedText) inv.encodeLive
  have encoded := pointEncode_replays (base + 3760#64) (publicKeyEncodeEntry windows s) inv.encode
  have finish := PublicKeyPath.fragment d.2.2.2.2.2.2.2.1 inv.encodedPC inv.encodedText inv.retLive
  have ret := PublicKeyPath.fragment d.2.2.2.2.2.2.2.2 inv.retPC (finish.keepCode inv.encodedText) inv.returned
  exact ⟨save.trans args, linkExpand, expand, mulArgs, callMul, mul, encodeArgs, callEncode, encoded, finish.trans ret⟩

end Crypto.Ed25519.PublicKey.ARM64
