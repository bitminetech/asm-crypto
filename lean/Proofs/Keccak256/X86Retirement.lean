import Proofs.Keccak256.X86Output

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (returnCode return_run restoredState restored_stack_and_link
  restored_status restored_register restored_direction restored_live)

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

def exitCode : List Instr := outputCode ++ returnCode 440#64 7

private theorem run_one (i : Instr) (s : Cpu) :
    runRoundCode [i] s = X86.step i s := rfl

private theorem as_native_run (code : List Instr) (s : Cpu) :
    runRoundCode code s = X86.run code s := rfl

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem digest_return (cpu : Cpu) (live : cpu.ms = none)
    (apart : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (cpu.regs.get .rsp) i.val + BitVec.ofNat 64 k.val -
        cpu.mem.readSize .q (cpu.regs.get .rsp + 424#64)).toNat)
    (retOutside : ∀ k : Fin 8,
      32 ≤ (cpu.regs.get .rsp + 488#64 + BitVec.ofNat 64 k.val -
        cpu.mem.readSize .q (cpu.regs.get .rsp + 424#64)).toNat)
    (target : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp + 488#64)) = true) :
    let out := runRoundCode exitCode cpu
    let dest := cpu.mem.readSize .q (cpu.regs.get .rsp + 424#64)
    out.rip = cpu.mem.readSize .q (cpu.regs.get .rsp + 488#64) ∧
      out.regs.get .rsp = cpu.regs.get .rsp + 496#64 ∧ out.ms = none ∧
      out.regs.get .rax = 0#64 ∧ out.flags.df = cpu.flags.df ∧
      byteView out.mem = writeWords (byteView cpu.mem) dest
        (fun i => cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsp) i)) 4 ∧
      ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) =
        out.mem.readSize .q (cpu.regs.get .rsp + 440#64 + BitVec.ofNat 64 (8 * (5 - i.val))) := by
  let dest := cpu.mem.readSize .q (cpu.regs.get .rsp + 424#64)
  let selected := X86.step selectOutput cpu
  have selectedEffect := load_reg cpu .rdi .rsp 424#64 8 live
  have outReg : selected.regs.get .rdi = dest := by
    change (X86.step selectOutput cpu).regs.get .rdi = _
    rw [selectOutput, selectedEffect]
    simp [dest]
  have coreReg : selected.regs.get .rsp = cpu.regs.get .rsp := by
    change (X86.step selectOutput cpu).regs.get .rsp = _
    rw [selectOutput, selectedEffect]
    simp (config := { decide := true }) [Regs.get_set_ne]
  have selLive : selected.ms = none := by change (X86.step selectOutput cpu).ms = _; rw [selectOutput, selectedEffect]; exact live
  have selDf : selected.flags.df = cpu.flags.df := by change (X86.step selectOutput cpu).flags.df = _; rw [selectOutput, selectedEffect]
  have selMem : selected.mem = cpu.mem := by change (X86.step selectOutput cpu).mem = _; rw [selectOutput, selectedEffect]
  have divide : ∀ i : Fin 4, ∀ k : Fin 8,
      32 ≤ (wordAddress (selected.regs.get .rsp) i.val + BitVec.ofNat 64 k.val - selected.regs.get .rdi).toNat := by
    rw [coreReg, outReg]
    exact apart
  let copied := runRoundCode (copyOutput 4) selected
  have write : OutputCopy selected copied 4 := copy_output selected selLive divide 4 (by decide)
  let ready := X86.step success copied
  have setStatus : ready = { copied with regs := copied.regs.set .rax 0#64, rip := copied.rip + 5#64 } := by
    change X86.step success copied = _
    have liveCopy : copied.ms = none := write.live
    rw [success, X86.step_mov_reg_imm .d .rax 0#64 liveCopy]
    rfl
  have frame : ready.regs.get .rsp = cpu.regs.get .rsp := by
    rw [setStatus]
    simpa (config := { decide := true }) [Regs.get_set_ne] using write.stack.trans coreReg
  have nowLive : ready.ms = none := by rw [setStatus]; exact write.live
  have memory : byteView ready.mem = writeWords (byteView cpu.mem) dest
      (fun i => cpu.mem.readSize .q (wordAddress (cpu.regs.get .rsp) i)) 4 := by
    rw [setStatus]
    simpa only [outReg, coreReg, selMem] using write.memory
  have ret : ready.mem.readSize .q (ready.regs.get .rsp + 440#64 + 48#64) =
      cpu.mem.readSize .q (cpu.regs.get .rsp + 488#64) := by
    rw [frame, BitVec.add_assoc]
    change ready.mem.readSize .q (cpu.regs.get .rsp + 488#64) = _
    rw [byteView_read64, byteView_read64, memory]
    exact read64_eq_of_cells _ (fun k => writeWords_outside _ _ _ 4 _ (retOutside k))
  have targetReady : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 440#64 + 48#64)) = true := by
    rw [ret]
    exact target
  have epilogue := return_run ready 440#64 7 nowLive targetReady
  have outputPath : runRoundCode outputCode cpu = ready := by
    simp only [outputCode, run_append, run_one]
    rfl
  have exactReturn : runRoundCode exitCode cpu = restoredState ready 440#64 7 := by
    unfold exitCode
    rw [run_append, outputPath, as_native_run, epilogue]
  dsimp only
  rw [exactReturn]
  obtain ⟨sp, link, mem⟩ := restored_stack_and_link ready 440#64 7
  refine ⟨link.trans ret, ?_, (restored_live _ _ _).trans nowLive, ?_, ?_, by rw [mem, memory], ?_⟩
  · rw [sp, frame, BitVec.add_assoc]
    rfl
  · rw [restored_status, setStatus]
    simp
  · rw [restored_direction, setStatus]
    exact write.direction.trans selDf
  · intro i
    rw [restored_register, mem, frame]

end Crypto.Keccak256.X86_64
