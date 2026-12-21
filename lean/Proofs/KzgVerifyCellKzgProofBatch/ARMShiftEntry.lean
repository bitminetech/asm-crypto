import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftLoop

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {y : Values} {p : Prefix} {i : Nat}

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

def init (s : State) := runDecoded (code .init) s

theorem init_effect (s : State) :
    Arrays.Keep s (init s) ∧ (init s).pc = s.pc + 4#64 ∧
    (init s).readReg64 .x27 = 0 ∧ (init s).mem = s.mem := by
  exact Clear.index_effect s

theorem init_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (code .init) s = decodedEvents (code .init) t := by
  exact Clear.index_trace s t pc sp

structure Entry (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (u s : State) : Prop where
  pc : s.pc = c.base + 1036#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Shifts.Progress l v y 0 s.mem
  pointer : s.readReg64 .x21 = Shifts.indices l v
  live : s.status = .Running

theorem Entry.first (h : Entry c l v p y u s) : Cursor c l v p y u 0 (init s) := by
  obtain ⟨keep,pc,num,mem⟩ := init_effect s
  refine ⟨?_,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,keep.2.2.2.1.trans h.pointer,?_,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [pc,h.pc,BitVec.add_assoc]; rfl
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.progress
  · rw [num];rfl

theorem Entry.path (h : Entry c l v p y u s) :
    Path c s (decodedEvents (code .init) s) (init s) :=
  replay (c := c) .init _ h.pc h.image ((init_effect s).1.2.2.2.2.2.2.2.2.2.trans h.live)

#print axioms init_effect
#print axioms init_trace
#print axioms Entry.first
#print axioms Entry.path
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
