import Proofs.Poly1305.State

namespace Crypto.Poly1305

inductive CallRoutine
  | initialize | absorb | emit | authenticate | seal | openPacket | chaCha20 | chaCha20Xor
  deriving DecidableEq

inductive CallLabel
  | macInit | macFull | macTail | macEmit
  | sealKey | sealInit | sealCipher | sealAad | sealData | sealLengths | sealEmit
  | openKey | openInit | openAad | openData | openLengths | openEmit | openCipher

def CallLabel.caller : CallLabel → CallRoutine
  | .macInit | .macFull | .macTail | .macEmit => .authenticate
  | .sealKey | .sealInit | .sealCipher | .sealAad | .sealData | .sealLengths | .sealEmit => .seal
  | _ => .openPacket

def CallLabel.callee : CallLabel → CallRoutine
  | .macInit | .sealInit | .openInit => .initialize
  | .macFull | .macTail | .sealAad | .sealData | .sealLengths | .openAad | .openData | .openLengths => .absorb
  | .macEmit | .sealEmit | .openEmit => .emit
  | .sealKey | .openKey => .chaCha20
  | .sealCipher | .openCipher => .chaCha20Xor

structure CallEncoding where
  offset : Nat
  displacement : Word

end Crypto.Poly1305
