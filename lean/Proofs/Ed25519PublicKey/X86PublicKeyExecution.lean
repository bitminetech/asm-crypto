import Proofs.Ed25519PublicKey.X86ExpandReplay
import Proofs.Ed25519PublicKey.X86PointMulExecution
import Proofs.Ed25519PublicKey.X86EncodeExecution
import Proofs.Ed25519PublicKey.X86PublicKeyImages

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (SeedAccess SeedPath SeedCallPlacement SeedCallView seedCall seedCall_replays)

abbrev PublicAccess := SeedAccess publicKeyImage
abbrev PublicPath := SeedPath publicKeyImage

def publicExpandDisplacement : Val := 1040#64 - 32#64
def publicMultiplyDisplacement : Val := 2624#64 - 53#64
def publicEncodeDisplacement : Val := 4672#64 - 66#64

def publicSaved (s : Cpu) := run publicKeySave s
def publicExpandReady (s : Cpu) := run publicKeyExpandArgs (publicSaved s)
def publicExpandEntry (s : Cpu) := step (seedCall publicExpandDisplacement) (publicExpandReady s)
def publicExpanded (windows : Bool) (s : Cpu) := expandReturned windows (publicExpandEntry s)
def publicMultiplyReady (windows : Bool) (s : Cpu) := run publicKeyMultiplyArgs (publicExpanded windows s)
def publicMultiplyEntry (windows : Bool) (s : Cpu) :=
  step (seedCall publicMultiplyDisplacement) (publicMultiplyReady windows s)
def publicMultiplied (windows : Bool) (s : Cpu) := mulReturned (publicMultiplyEntry windows s)
def publicEncodeReady (windows : Bool) (s : Cpu) := run publicKeyEncodeArgs (publicMultiplied windows s)
def publicEncodeEntry (windows : Bool) (s : Cpu) :=
  step (seedCall publicEncodeDisplacement) (publicEncodeReady windows s)
def publicEncoded (windows : Bool) (base : Val) (s : Cpu) :=
  encodeReturned (base + 4672#64) (publicEncodeEntry windows s)
def publicKeyReturned (windows : Bool) (base : Val) (s : Cpu) :=
  run publicKeyRestore (publicEncoded windows base s)

structure PublicKeyPlacement (windows : Bool) (base : Val) (authority : Authority) (s : Cpu) where
  save : PublicAccess base authority s publicKeySave
  expandArgs : PublicAccess base authority (publicSaved s) publicKeyExpandArgs
  expandCall : SeedCallPlacement publicKeyImage base authority (publicExpandReady s) 27 publicExpandDisplacement
  expand : ExpandPlacement windows (base + 1040#64) authority (publicExpandEntry s)
  multiplyArgs : PublicAccess base authority (publicExpanded windows s) publicKeyMultiplyArgs
  multiplyCall : SeedCallPlacement publicKeyImage base authority (publicMultiplyReady windows s) 48 publicMultiplyDisplacement
  multiply : PointMulPlacement (base + 2624#64) authority (publicMultiplyEntry windows s)
  encodeArgs : PublicAccess base authority (publicMultiplied windows s) publicKeyEncodeArgs
  encodeCall : SeedCallPlacement publicKeyImage base authority (publicEncodeReady windows s) 61 publicEncodeDisplacement
  encode : EncodePlacement (base + 4672#64) authority (publicEncodeEntry windows s)
  restore : PublicAccess base authority (publicEncoded windows base s) publicKeyRestore

structure PublicKeyExecution (windows : Bool) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  expandArgs : PublicPath base authority s (publicExpandReady s)
  expandCall : SeedCallView publicKeyImage base authority (publicExpandReady s)
    (publicExpandEntry s) publicExpandDisplacement
  expand : ExpandExecution windows (base + 1040#64) authority (publicExpandEntry s)
  multiplyArgs : PublicPath base authority (publicExpanded windows s) (publicMultiplyReady windows s)
  multiplyCall : SeedCallView publicKeyImage base authority (publicMultiplyReady windows s)
    (publicMultiplyEntry windows s) publicMultiplyDisplacement
  multiply : PointMulExecution (base + 2624#64) authority (publicMultiplyEntry windows s)
  encodeArgs : PublicPath base authority (publicMultiplied windows s) (publicEncodeReady windows s)
  encodeCall : SeedCallView publicKeyImage base authority (publicEncodeReady windows s)
    (publicEncodeEntry windows s) publicEncodeDisplacement
  encode : EncodeExecution (base + 4672#64) authority (publicEncodeEntry windows s)
  ret : PublicPath base authority (publicEncoded windows base s) (publicKeyReturned windows base s)

attribute [local irreducible] run expandReturned mulReturned encodeReturned

set_option maxRecDepth 8192 in
theorem publicKey_replays {windows base authority s}
    (place : PublicKeyPlacement windows base authority s) : PublicKeyExecution windows base authority s :=
  ⟨(SeedPath.fragment place.save).trans (SeedPath.fragment place.expandArgs),
    seedCall_replays publicKeyImage base authority _ _ _ (by decide) publicKey_decodes.2.2.1 place.expandCall,
    expand_replays windows _ _ _ place.expand,
    SeedPath.fragment place.multiplyArgs,
    seedCall_replays publicKeyImage base authority _ _ _ (by decide) publicKey_decodes.2.2.2.2.1 place.multiplyCall,
    pointMul_replays place.multiply,
    SeedPath.fragment place.encodeArgs,
    seedCall_replays publicKeyImage base authority _ _ _ (by decide) publicKey_decodes.2.2.2.2.2.2.1 place.encodeCall,
    pointEncode_replays place.encode, SeedPath.fragment place.restore⟩

end Crypto.Ed25519.PublicKey.X86_64
