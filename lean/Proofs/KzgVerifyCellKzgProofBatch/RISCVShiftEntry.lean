import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftLoop

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {y : Values} {p : Prefix} {i : Nat}

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

def init (s : CPU) := execute (code .init) s

theorem init_effect (s : CPU) :
    Arrays.Keep s (init s) ∧ (init s).pc = s.pc + 2#64 ∧
    (init s).reg 25 = 0 ∧ (init s).mem = s.mem := by
  exact Clear.index_effect s

theorem init_trace (s t : CPU) (pc : s.pc = t.pc) :
    observations (code .init) s = observations (code .init) t := by
  exact Clear.index_trace s t pc

structure Entry (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (u s : CPU) : Prop where
  pc : s.pc = c.base + 794#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Shifts.Progress l v y 0 s.mem
  pointer : s.reg 19 = Shifts.indices l v

theorem Entry.first (h : Entry c l v p y u s) : Cursor c l v p y u 0 (init s) := by
  obtain ⟨keep,pc,num,mem⟩ := init_effect s
  refine ⟨?_,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,keep.2.2.2.1.trans h.pointer,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc]; rfl
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.progress
  · rw [num];rfl

theorem Entry.path (h : Entry c l v p y u s) :
    Path c s (observations (code .init) s) (init s) :=
  replay (c := c) .init _ h.pc h.image ⟨rfl,trivial⟩

#print axioms init_effect
#print axioms init_trace
#print axioms Entry.first
#print axioms Entry.path
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
