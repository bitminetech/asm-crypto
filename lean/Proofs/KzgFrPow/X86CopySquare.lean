import Proofs.KzgFrPow.X86LinkedCode
import Proofs.ChaCha20.X86BlockLocality

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.FrPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.ARM64.Imported (DataAccess)

def atStack (offset : Val) : Ea := { base := some .rsp, disp := offset }

def copySquare : List Instr :=
  [⟨.vload .dqu .x0 (atStack 64), 6⟩, ⟨.vstore .dqu (atStack 0) .x0, 5⟩,
   ⟨.vload .dqu .x0 (atStack 80), 6⟩, ⟨.vstore .dqu (atStack 16) .x0, 6⟩]

theorem copy_square_decoded :
    [powerAt 0xde, powerAt 0xe4, powerAt 0xe9, powerAt 0xef] = copySquare.map some := by
  decide +kernel

def lowerCopy (s : Cpu) : Cpu :=
  let p := s.regs.get .rsp
  let v := s.readMem128 (p + 64#64)
  ((s.setXmm .x0 v).writeMem128 p v).setRip (s.rip + 11#64)

def squareCopied (s : Cpu) : Cpu :=
  let t := lowerCopy s
  let p := s.regs.get .rsp
  let v := t.readMem128 (p + 80#64)
  ((t.setXmm .x0 v).writeMem128 (p + 16#64) v).setRip (s.rip + 23#64)

theorem copy_square_effect (s : Cpu) (live : s.ms = none) : execute copySquare s = squareCopied s := by
  simp (config := {decide := true}) [copySquare, squareCopied, lowerCopy, atStack, execute, step, Cpu.stopped, live,
    Op.lockIllegal, VMovKind.aligned, Ea.addr, Ea.offset, Cpu.setXmm, Cpu.setRip, Cpu.getXmm,
    Cpu.writeMem128, Cpu.writeMem, Cpu.getReg, BitVec.add_assoc]

theorem copy_square_accesses (s : Cpu) (live : s.ms = none) :
    (copySquare.zipIdx.map fun (op, i) => accessed op (execute (copySquare.take i) s)) =
      [some [⟨false, s.regs.get .rsp + 64#64, 16⟩], some [⟨true, s.regs.get .rsp, 16⟩],
       some [⟨false, s.regs.get .rsp + 80#64, 16⟩], some [⟨true, s.regs.get .rsp + 16#64, 16⟩]] := by
  simp (config := {decide := true}) [copySquare, atStack, execute, accessed, Crypto.ChaCha20.X86_64.accessForms,
    Crypto.X86_64.AccessForm.eval, step, Cpu.stopped, live, Op.lockIllegal, VMovKind.aligned,
    Ea.addr, Ea.offset, Cpu.setXmm, Cpu.setRip, Cpu.getXmm, Cpu.writeMem128, Cpu.writeMem, Cpu.getReg,
    BitVec.add_assoc]

end Crypto.Kzg.FrPow.X86_64
