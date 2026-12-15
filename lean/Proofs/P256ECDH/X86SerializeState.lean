import Proofs.P256ECDH.X86SerializeOutside
import Proofs.P256ECDH.X86EntryReplay

namespace Crypto.P256.ECDH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def loadedX (s : Cpu) : Cpu := execute (coordinateSource 224) s
def emittedX (s : Cpu) : Cpu := execute (coordinateOutput 0) (loadedX s)
def serialized (s : Cpu) : Cpu := step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (emittedX s)

theorem serialize_shape (s : Cpu) : execute serializeCode s = serialized s := by
  simp only [serializeCode, serialized, emittedX, loadedX,
    execute_append, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

end Crypto.P256.ECDH.X86_64
