import Proofs.BlsFpSub.X86StandardPrefix
namespace Crypto.BlsFpSub.X86_64.Standard
open X86
open Crypto.ChaCha20.X86_64 (execute)
def program := code
def fullCode := entryMoves ++ code
end Crypto.BlsFpSub.X86_64.Standard
