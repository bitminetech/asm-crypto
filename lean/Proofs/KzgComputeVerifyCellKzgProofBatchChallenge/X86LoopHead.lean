import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Phase
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Screened
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Bounds
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

structure Working (s : Cpu) (b : Buffers) (q : Request) (k : Nat) : Prop where
  ready : b.Ready q
  payload : b.Payload q (byteView s.mem)
  table : b.Built q (byteView s.mem) k
  commitments : s.regs.get .rbx = b.commitments.data
  commitmentIndices : s.regs.get .rbp = b.commitmentIndices.data
  cellIndices : s.regs.get .r12 = b.cellIndices.data
  cells : s.regs.get .r13 = b.cells.data
  proofs : s.regs.get .r14 = b.proofs.data
  dest : s.regs.get .r15 = b.request.base
  m : s.mem.readSize .q (s.regs.get .rsp) = BitVec.ofNat 64 q.m
  n : s.mem.readSize .q (s.regs.get .rsp + 8#64) = BitVec.ofNat 64 q.n
  live : s.ms = none
  frame : LocalFrame s b

def cursor (s : Cpu) : Phase → Val
  | .index => s.regs.get .rax
  | _ => s.mem.readSize .q (s.regs.get .rsp + 16#64)

structure AtHead (s : Cpu) (b : Buffers) (q : Request) (p : Phase) (i : Nat) : Prop where
  data : Working s b q (p.filled q i)
  position : cursor s p = BitVec.ofNat 64 i
  bound : i ≤ p.count q

variable {s u : Cpu} {b : Buffers} {q : Request}

theorem LengthInputs.start (a : LengthInputs s b q) (v : b.Ready q)
    (frame : LocalFrame s b) :
    Placed s (installed s) b q ∧ AtHead (installed s) b q .commit 0 := by
  obtain ⟨p,raw,built,zero⟩ := a.place v frame
  have m := p.locals_kept v frame ⟨0,by decide⟩
  have n := p.locals_kept v frame ⟨1,by decide⟩
  change (installed s).mem.readSize .q ((installed s).regs.get .rsp + 0#64) =
    s.mem.readSize .q (s.regs.get .rsp + 0#64) at m
  rw [BitVec.add_zero,BitVec.add_zero] at m
  change (installed s).mem.readSize .q ((installed s).regs.get .rsp + 8#64) =
    s.mem.readSize .q (s.regs.get .rsp + 8#64) at n
  exact ⟨p,⟨⟨v,raw,built,p.commitments,p.commitmentIndices,p.cellIndices,p.cells,p.proofs,
    p.dest,m.trans a.m,n.trans a.n,p.live,p.localFrame frame⟩,zero,Nat.zero_le _⟩⟩

#print axioms LengthInputs.start
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
