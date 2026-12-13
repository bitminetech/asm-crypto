import Proofs.BlsFp6MulVStandard.ARMInvocation
import Proofs.BlsFp6MulVStandard.ARMCopyRotation
import Proofs.BlsFp2MulNrStandard.ARMResult

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp2MulNrStandard.ARM64
  (Routes Path finish run result_state preserved output_word outside_result left dst lane answer serial_memory answerMemory savedMemory)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite frameMem)
open Crypto.X25519.Add (Word)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def childFinish (s : Arm64.State) := finish (fp2Base s) (childEntry s)

private theorem child_effect_at (s : Arm64.State) (c : Crypto.BlsFp2MulNrStandard.ARM64.Call (fp2Base s))
    (sp : c.cpu.sp = temporary s) (resume : c.cpu.readReg64 .lr = s.pc + 52#64)
    (mem : c.cpu.mem = frameMem s 96#64)
    (savedDst : c.cpu.readReg64 .x19 = output s)
    (savedSrc : c.cpu.readReg64 .x20 = input s)
    (work : Crypto.BlsFp2MulNrStandard.ARM64.frame c.cpu = innerStack s)
    (addrOut : (dst c.cpu).base = temporary s)
    (src : readFp2 c.cpu.mem (left c.cpu).base = (Crypto.BlsFp6Neg.readFp6 s.mem (input s)).c2) :
    ∃ route : Routes c, Path (fp2Base s) c.cpu route.observations (finish (fp2Base s) c.cpu) ∧
      ChildState s (finish (fp2Base s) c.cpu) ∧ (finish (fp2Base s) c.cpu).readReg64 .x0 = 0#64 := by
  obtain ⟨r, path⟩ := run c
  have state := result_state c r.lowReady r.highReady
  have regs := preserved c r.lowReady r.highReady
  have val0 := output_word c r.lowReady r.highReady false
  have val1 := output_word c r.lowReady r.highReady true
  have outputWords : readFp2 (finish (fp2Base s) c.cpu).mem (temporary s) =
      Crypto.BlsFp2MulNr.multiplyNonresidue (Crypto.BlsFp6Neg.readFp6 s.mem (input s)).c2 := by
    rw [← src, ← addrOut]
    have lo : (Crypto.BlsFp2MulNrStandard.ARM64.lane (dst c.cpu) false).base =
      (dst c.cpu).base := by
      simp [lane, Crypto.BlsFp2MulNrStandard.ARM64.offset, Crypto.HMACSHA256.regionSlice]
    have loInput : (lane (left c.cpu) false).base = (left c.cpu).base := by
      simp [lane, Crypto.BlsFp2MulNrStandard.ARM64.offset, Crypto.HMACSHA256.regionSlice]
    unfold readFp2 Crypto.BlsFp2MulNr.multiplyNonresidue
    simp only [answer, lo, loInput] at val0 val1
    exact congrArg₂ Crypto.BlsFp2Add.Coefficients.mk val0 val1
  refine ⟨r, path, ⟨outputWords, state.2.1.trans resume, state.2.2.1.trans sp,
    state.1, ?_, ?_, ?_, ?_, ?_⟩, state.2.2.2⟩
  · exact (regs.regs 19#5 (by decide)).trans savedDst
  · exact (regs.regs 20#5 (by decide)).trans savedSrc
  · intro q h
    rw [serial_memory c r.lowReady r.highReady, answerMemory, Crypto.BlsFpNeg.ARM64.writeWords,
      savedMemory]
    apply writeWords_canRead
    apply writeWords_canRead
    apply writeWords_canRead
    rw [mem]
    exact writeWords_canRead _ _ _ _ _ _ h
  · intro q h
    rw [serial_memory c r.lowReady r.highReady, answerMemory, Crypto.BlsFpNeg.ARM64.writeWords,
      savedMemory, mem, frameMem]
    simpa only [Crypto.BlsFpNeg.ARM64.writeWords, writeWords_canWrite] using h
  · intro q frame dest
    have d : dst c.cpu = localResult s := by
      change Crypto.Baseline.Region.mk (dst c.cpu).base 96 = localResult s
      rw [addrOut, local_region]
      rfl
    have outside := outside_result c r.lowReady r.highReady q
      (fun h => dest (d ▸ h)) (fun h => frame (work ▸ h))
    exact outside.trans (congrArg (fun m : Arm64.Memory => m.cells q) mem)

theorem child_effect (s : Arm64.State) (inv : Invocation s) :
    ∃ route : Routes (childInvocation s inv),
      Path (fp2Base s) (childEntry s) route.observations (childFinish s) ∧
      ChildState s (childFinish s) ∧ (childFinish s).readReg64 .x0 = 0#64 := by
  have p := prepared_boundary s inv.boundary
  have e := placed_child s p
  have jumped := child_branch s
  exact child_effect_at s (childInvocation s inv) e.2.2.2.1 e.2.1 e.2.2.1
    ((jumped.registers .x19 (by decide)).trans p.savedDst)
    ((jumped.registers .x20 (by decide)).trans p.savedSrc)
    (inner_region s p) e.2.2.2.2.2.1 (input_words s inv.boundary p)

end Crypto.BlsFp6MulVStandard.ARM64
