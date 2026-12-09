import Proofs.P256PublicKey.X86SerializeTag
import Proofs.P256PublicKey.X86AffineSpills

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def tagged (s : Cpu) : Cpu := step tagInstruction s
def loadedX (s : Cpu) : Cpu := execute (coordinateSource 224) (tagged s)
def emittedX (s : Cpu) : Cpu := execute (coordinateOutput 1) (loadedX s)
def loadedY (s : Cpu) : Cpu := execute (coordinateSource 256) (emittedX s)
def emittedY (s : Cpu) : Cpu := execute (coordinateOutput 33) (loadedY s)
def serialized (s : Cpu) : Cpu := step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (emittedY s)

theorem serialize_shape (s : Cpu) : execute serializeCode s = serialized s := by
  simp only [serializeCode, serialized, emittedY, loadedY, emittedX, loadedX, tagged,
    execute_append, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, tagInstruction]

end Crypto.P256.PublicKey.X86_64
