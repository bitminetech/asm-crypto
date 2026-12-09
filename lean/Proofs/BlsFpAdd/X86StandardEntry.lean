import Proofs.BlsFpAdd.X86StandardSerial
namespace Crypto.BlsFpAdd.X86_64.Standard
open X86 Crypto.BlsFpNeg.X86_64 Crypto.BlsFpSub Crypto.ChaCha20.X86_64 Crypto.X86_64


private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by simp only [execute, List.foldl_append]

attribute [local irreducible] execute code memoryWords writeWords addResidues

def fullCode : List Instr := entryMoves ++ code

theorem full_decoded_exact : Crypto.BlsFpAdd.StandardImage.x86Instructions.mapM decode = some fullCode := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem transport_serial (s mid : Cpu) (live : mid.ms = none) (boundary : Boundary mid)
    (rdi : mid.regs.get .rdi = s.regs.get .rdx) (rsi : mid.regs.get .rsi = s.regs.get .rdi)
    (rdx : mid.regs.get .rdx = s.regs.get .rsi) (rsp : mid.regs.get .rsp = s.regs.get .rsp)
    (mem : mid.mem = s.mem) :
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    let out := execute code mid
    byteView out.mem = writeWords (writeWords (byteView s.mem) (s.regs.get .rdx) (addLimbs a b).1)
      (s.regs.get .rdx) (addResidues a b) ∧ out.ms = none ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.regs.get .rax = 0#64 := by
  have core := serial mid live boundary
  dsimp only at core ⊢
  have values (p : Val) : memoryWords mid p = memoryWords s p := by
    simp [memoryWords, mem]
  rw [rdi, rsi, rdx, rsp, mem, values, values] at core
  exact core

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem entry_serial (s : Cpu) (live : s.ms = none) (boundary : Boundary (execute entryMoves s)) :
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    let out := execute fullCode s
    byteView out.mem = writeWords (writeWords (byteView s.mem) (s.regs.get .rdx) (addLimbs a b).1)
      (s.regs.get .rdx) (addResidues a b) ∧ out.ms = none ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.regs.get .rax = 0#64 := by
  obtain ⟨rdi, rsi, rdx, rsp, mem, live', _⟩ := prefix_effect s live
  have execution : execute fullCode s = execute code (execute entryMoves s) := execute_append _ _ _
  rw [execution]
  exact transport_serial s (execute entryMoves s) live' boundary rdi rsi rdx rsp mem

#print axioms entry_serial

end Crypto.BlsFpAdd.X86_64.Standard
