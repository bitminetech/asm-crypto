import Proofs.SHA512Blocks.BoundaryTrace
import Proofs.SHA512OneShot.X86BlockLoopControl

namespace Crypto.SHA512Blocks.X86_64

open X86
open Crypto.SHA512Block.X86_64 (blockImage blockEnterCode blockGateCode blockRestoreCode)
open Crypto.Poly1305.X86_64 (decodeChunk)

def nativeEnter := blockEnterCode ++ [countLoad]
def nativeGate := [countLoad] ++ blockGateCode
def nativeReturn := statusWrite :: blockRestoreCode

theorem nativeEnter_bound : (blockImage.take 8).mapM decodeChunk = some nativeEnter := by decide +kernel

theorem nativeGate_bound : ((blockImage.drop 7).take 3).mapM decodeChunk = some nativeGate := by decide +kernel

theorem nativeReturn_bound : (blockImage.drop 329).mapM decodeChunk = some nativeReturn := by decide +kernel

theorem nativeGate_serial (s : Cpu) :
    run nativeGate s = run blockGateCode (step countLoad s) := by
  simp only [nativeGate, List.singleton_append, run, List.foldl_cons]

theorem nativeReturn_serial (s : Cpu) :
    run nativeReturn s = run blockRestoreCode (step statusWrite s) := by
  simp only [nativeReturn, run, List.foldl_cons]

end Crypto.SHA512Blocks.X86_64
