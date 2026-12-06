import Proofs.Ed25519PublicKey.X86LinkedHash
import Proofs.Ed25519PublicKey.X86LinkedEncoding
import Proofs.Ed25519PublicKey.X86PublicKeyReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (seedDecode)
open Crypto.Ed25519.PublicKey (reference)

private theorem publicKeyFetch (windows : Bool) (base : Val) (s : Cpu) :
    Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base s = routineFetch windows base .publicKey s := by
  cases windows <;> simp [routineFetch, imageBase, x86Profile, routineExtent]

attribute [local irreducible] publicKeyReturned

set_option maxRecDepth 8192 in
theorem PublicKeyExecution.linkedEncoded {windows base authority s}
    (execution : PublicKeyExecution windows base authority s) :
    LinkedPath windows base authority s (publicEncoded windows base s) := by
  have fetch := publicKeyFetch windows base
  have expandArgs := LinkedPath.fromScalar fetch execution.expandArgs
  have expandCall := LinkedPath.fromCall fetch execution.expandCall
  have expand := execution.expand.linked
  have multiplyArgs := LinkedPath.fromScalar fetch execution.multiplyArgs
  have multiplyCall := LinkedPath.fromCall fetch execution.multiplyCall
  have multiply := PointMulExecution.linked (windows := windows) execution.multiply
  have encodeArgs := LinkedPath.fromScalar fetch execution.encodeArgs
  have encodeCall := LinkedPath.fromCall fetch execution.encodeCall
  have encode := EncodeExecution.linked (windows := windows) execution.encode
  exact expandArgs.trans (expandCall.trans (expand.trans
    (multiplyArgs.trans (multiplyCall.trans (multiply.trans
      (encodeArgs.trans (encodeCall.trans encode)))))))

set_option maxRecDepth 8192 in
theorem PublicKeyExecution.linked {windows base authority s}
    (execution : PublicKeyExecution windows base authority s) :
    LinkedPath windows base authority s (publicKeyReturned windows base s) :=
  execution.linkedEncoded.trans (LinkedPath.fromScalar (publicKeyFetch windows base) execution.ret)

end Crypto.Ed25519.PublicKey.X86_64
