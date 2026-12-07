import Proofs.SHA512OneShot.ARM64FinalClear
import Proofs.SHA512OneShot.ARM64UpdateBlockTrace
import Proofs.SHA512OneShot.ARM64ClearTraceCore

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (seedFinalProgram)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_canWrite)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted localInstruction)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)

theorem clearPrefix_trace {base : Word} {s t : Arm64.State}
    (pcS : s.pc = base + 112#64) (pcT : t.pc = base + 112#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (zeroS : s.readReg64 .x10 = 0#64) (zeroT : t.readReg64 .x10 = 0#64)
    (writeS : ∀ i : Fin 14, s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 14, t.mem.canWrite (t.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (sp : s.sp = t.sp) (buf : s.readReg64 .x21 = t.readReg64 .x21) :
    ∀ n ≤ 14, ∃ es, LinkedReplay s es (clearPrefix s n) ∧ LinkedReplay t es (clearPrefix t n) ∧ es.length = n * 4 :=
  clearPrefix_trace_at clear_decodes.2.2 pcS pcT textS textT liveS liveT zeroS zeroT writeS writeT sp buf

end Crypto.SHA512OneShot.ARM64
