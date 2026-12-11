import Proofs.BlsFp2Sgn0.RISCVResult
import Proofs.Poly1305.RISCV64AeadGatePath

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU Reg Width)
open Crypto.Poly1305.RISCV64 (Op DataGrants dataGrants_append fragment_replay observations execute_keeps_register align_link)
open Crypto.BlsFpCanonical.RISCV64 (savedReg frameBase frame_exit afterFrame after_frame_memory restored_stack saved_register_restored restoreLoads epilogue phase_grants saved permitted_after)
open Crypto.Kzg.FrCanonical.RISCV64 (read_window write_window)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

private abbrev runCore := Crypto.Poly1305.RISCV64.execute

variable {base : Addr} {c : Invocation base}

def emitCode : List Op := coreOps emit

theorem emitExact : emitCode.map Crypto.AES128CTR.RISCV64.Op.core = emit := by decide +kernel

def finished (s : CPU) := runCore epilogue (emitted s)

private theorem emit_grants {s : CPU} {events : List (List Access)} (path : LinkedRun base c.cpu events s)
    (ready : BeforeEmit c s) : DataGrants emitCode s := by
  let beforeStore := emitCode.dropLast
  have scratchAccess := scratch_read path 0 (by decide) (by decide)
  have position : (scratch c.cpu).base = frameBase c.cpu := scratch_location c.cpu
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, position, ← ready.stack] at scratchAccess
  have first : DataGrants beforeStore s := by
    refine ⟨?_, rfl, rfl, trivial⟩
    simp only [Crypto.X25519.Add.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil, Bool.and_true]
    change (Access.read (s.reg 2#5 + 0#64) .double).permitted s.mem = true
    rw [BitVec.add_zero]
    exact scratchAccess
  have dst : (runCore beforeStore s).reg 9#5 = (outputRegion c.cpu).base := by
    have h := execute_keeps_register beforeStore s 9#5 (by decide +kernel)
    exact h.trans ready.output
  have allowed := write_window c.cpu _ c.outputValid c.outputAlign c.writeOutput 0 (by decide) (by decide : 0 + 8 ≤ 8)
  have write : (Access.write ((runCore beforeStore s).reg 9#5 + 0#64) .double).permitted (runCore beforeStore s).mem = true := by
    rw [dst]
    apply permitted_after
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, path.keeps_write _ _ allowed.2⟩
  change DataGrants (beforeStore ++ [Crypto.X25519.Add.RISCV64.scalar (.store .double 5 9 0) 4]) s
  rw [dataGrants_append]
  refine ⟨first, ?_, trivial⟩
  simp only [Crypto.X25519.Add.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil, Bool.and_true]
  exact write

private theorem restore_grants {s : CPU} {events : List (List Access)} (path : LinkedRun base c.cpu events s)
    (ready : BeforeEmit c s) : DataGrants epilogue (emitted s) := by
  have effect := emitted_effect s
  have stack : (emitted s).reg 2#5 = (outerFrame c.cpu).base := effect.stack.trans (ready.stack.trans (outer_location _).symm)
  have frame : SizedWindows 160 [2#5] [] (emitted s) := by
    refine ⟨?_, by simp⟩
    intro reg member offset aligned fits
    obtain rfl := List.mem_singleton.mp member
    rw [stack]
    apply read_window (emitted s) _ (outer_valid c) (outer_aligned c) _ offset aligned fits
    intro p held
    rw [effect.result]
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ (path.keeps_read _ _ (c.readStack p (outer_inside c p held)))
  change DataGrants (restoreLoads saved.zipIdx ++
    [Crypto.X25519.Add.RISCV64.scalar (.addi 2 2 160) 2, Crypto.X25519.Add.RISCV64.scalar .ret 2]) (emitted s)
  rw [dataGrants_append]
  exact ⟨phase_grants frame (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

private theorem execute_emit (s : CPU) : Crypto.Poly1305.RISCV64.execute emitCode s = emitted s :=
  (lift_execute emitCode s).symm.trans (congrArg (fun program => execute program s) emitExact)

theorem execute_exit (s : CPU) : Crypto.Poly1305.RISCV64.execute exitCode s = finished s := by
  change Crypto.Poly1305.RISCV64.execute (emitCode ++ epilogue) s = _
  rw [Crypto.X25519.Add.RISCV64.execute_append, execute_emit]
  rfl

structure TailResult (c : Invocation base) (s : CPU) : Prop where
  value : s.mem.read64 (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  statusCode : s.reg 10#5 = 0#64
  returns : s.pc = c.cpu.reg 1#5
  stack : s.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, s.reg (savedReg i) = c.cpu.reg (savedReg i)

private theorem read_result (m : Arm64.Memory) (atAddr value : Addr) : (m.write64 atAddr value).read64 atAddr = value := by
  have same := writeWords_word m atAddr (fun _ => value) 1 0 (by decide) (by decide)
  simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, BitVec.add_zero] using same

theorem tail_native {s : CPU} {events : List (List Access)}
    (before : LinkedRun base c.cpu events s) (ready : BeforeEmit c s)
    (status : s.reg 10#5 = 0#64)
    (saved : ∀ i : Fin 13, (emitted s).mem.read64 (frameBase c.cpu + BitVec.ofNat 64 (48 + 8 * i.val)) =
      c.cpu.reg (savedReg i)) :
    LinkedRun base s (observations exitCode s) (finished s) ∧ TailResult c (finished s) := by
  have permits : DataGrants exitCode s := by
    change DataGrants (emitCode ++ epilogue) s
    rw [dataGrants_append, execute_emit]
    exact ⟨emit_grants before ready, restore_grants before ready⟩
  have pos : s.pc = Image.afterFlag.address base + BitVec.ofNat 64 10 := by
    rw [ready.pc]
    change base + 82#64 = base + 72#64 + 10#64
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨seen, native⟩ := fragment_replay exit_checked pos (c.keeps_image before .afterFlag) (at_image before .afterFlag) permits
  rw [execute_exit] at native
  have run : LinkedRun base s (seen ++ []) (finished s) := .segment (image := .afterFlag) trivial native (.done _)
  rw [List.append_nil, native.observations_eq] at run
  have shape : finished s = afterFrame (emitted s) := frame_exit _
  have effect := emitted_effect s
  have sp := effect.stack.trans ready.stack
  refine ⟨run, ?_, ?_, ?_, ?_, ?_⟩
  · rw [shape, after_frame_memory, effect.result, ready.output, ready.value, read_result]
  · rw [← execute_exit]
    exact (execute_keeps_register exitCode s 10#5 (by decide +kernel)).trans status
  · rw [shape]
    change ((emitted s).mem.read64 ((emitted s).reg 2#5 + 48#64) &&& (-2#64)) = _
    rw [sp, show (emitted s).mem.read64 (frameBase c.cpu + 48#64) = c.cpu.reg 1#5 from saved 0]
    exact align_link _ c.returnAlign
  · rw [shape, restored_stack, sp, frameBase, BitVec.sub_add_cancel]
  · intro i
    rw [shape, saved_register_restored, sp]
    exact saved i

end Crypto.BlsFp2Sgn0.RISCV64
