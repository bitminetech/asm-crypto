import Proofs.SHA512Blocks.ARM64CallerHandoff
import Proofs.SHA512OneShot.ARM64PadBlockTrace

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Poly1305.ARM64 (Replay checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (seedMarkerCode zeroTestCode zeroByteCode)
open Crypto.SHA512OneShot.ARM64 (PadInput padTraceCode padBlock padBlock_tracePublic_at)

private theorem marker_checked : checkStraightLine final 40 seedMarkerCode = true := by decide +kernel
private theorem test_checked : checkStraightLine final 60 zeroTestCode = true := by decide +kernel
private theorem clear_checked : checkStraightLine final 68 zeroByteCode = true := by decide +kernel

theorem finalPad_tracePublic {base : Word} {s t : Arm64.State} (length : Word)
    (a : PadInput s length) (b : PadInput t length)
    (pcS : s.pc = base + 40#64) (pcT : t.pc = base + 40#64)
    (textS : (final base).CodeLoaded s.mem) (textT : (final base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (sp : s.sp = t.sp) (ctx : s.readReg64 .x19 = t.readReg64 .x19)
    (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    let n := length.toNat % 128
    ∃ events, Replay (final base) s (padTraceCode n) events (padBlock s n) ∧
      Replay (final base) t (padTraceCode n) events (padBlock t n) :=
  padBlock_tracePublic_at marker_checked test_checked clear_checked length a b pcS pcT textS textT liveS liveT sp ctx buffer

end Crypto.SHA512Blocks.ARM64.Caller
