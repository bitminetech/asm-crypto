import Proofs.KzgVerifyCellKzgProofBatch.X86PacketSource
import Proofs.KzgVerifyCellKzgProofBatch.X86SumVector

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open X86 Crypto.Baseline
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Sum.VectorCopy (Walk)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory from Proofs.KzgShiftVals.X86Copy

def address (r : GPR) : Ea := {base := some r,index := some .r9}
def cycle : List Instr :=
  [⟨.mov .q (.reg .r10) (.mem (address .rsi)),4⟩,
   ⟨.mov .q (.mem (address .rdi)) (.reg .r10),4⟩,
   ⟨.bin .add .q (.reg .r9) (.imm 8),4⟩,
   ⟨.bin .cmp .q (.reg .r9) (.imm 144),7⟩,⟨.jcc .b (-21#64),2⟩]

def pair (i : Nat) : List Instr :=
  [⟨.vload .dqu .x0 {base := some .rbx,disp := BitVec.ofNat 64 (1198080 + 16 * i)},8⟩,
   ⟨.vstore .dqu {base := some .r12,disp := BitVec.ofNat 64 (152 + 16 * i)} .x0,10⟩]

def moves : Nat → List Instr
  | 0 => []
  | i+1 => moves i ++ pair i

theorem cycle_linked (adx : Bool) :
    Native.checkSequence (Calls.bytes adx .verify) 1858 cycle = true := by
  cases adx <;> decide +kernel

theorem moves_linked (adx : Bool) :
    Sum.VectorCopy.checked (Calls.bytes adx .verify) 1879 (moves 18) = true := by
  cases adx <;> decide +kernel

def src (s : Cpu) := s.regs.get .rbx + 1198080#64
def dst (s : Cpu) := s.regs.get .r12 + 152#64

def shifted (p : Val) (i : Nat) := p + BitVec.ofNat 64 (16 * i)

theorem pair_effect (i : Nat) (s : Cpu) (live : s.ms = none) :
    execute (pair i) s = copyPair s (shifted (src s) i) (shifted (dst s) i) 18 := by
  simp (config := {decide := true}) [pair,shifted,src,dst,copyPair,execute,X86.step,Cpu.stopped,live,
    Op.lockIllegal,VMovKind.aligned,Ea.addr,Ea.offset,Cpu.setXmm,Cpu.setRip,Cpu.getXmm,
    Cpu.writeMem128,Cpu.writeMem,Cpu.getReg,BitVec.add_assoc,BitVec.ofNat_add]

theorem pair_trace (i : Nat) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (key : s.regs.get .rbx = t.regs.get .rbx)
    (base : s.regs.get .r12 = t.regs.get .r12) :
    Sum.VectorCopy.trace (pair i) s = Sum.VectorCopy.trace (pair i) t := by
  simp (config := {decide := true}) [Sum.VectorCopy.trace,pair,accessed,Crypto.ChaCha20.X86_64.accessForms,
    Crypto.X86_64.AccessForm.eval,X86.step,Cpu.stopped,ls,lt,VMovKind.aligned,
    Ea.addr,Ea.offset,Cpu.setXmm,Cpu.setRip,pc,key,base]

#print axioms cycle_linked
#print axioms moves_linked
#print axioms pair_effect
#print axioms pair_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
