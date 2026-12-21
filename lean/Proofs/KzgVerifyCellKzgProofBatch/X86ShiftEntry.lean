import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftLoop

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

def init (s : Cpu) := execute (code .init) s

theorem init_effect (s : Cpu) (live : s.ms = none) :
    Arrays.Keep s (init s) ∧ (init s).rip = s.rip + 2#64 ∧
    (init s).regs.get .rcx = 0 ∧ (init s).mem = s.mem := by
  simp only [init,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [Arrays.Keep,Value.trunc,Value.writeView,Size.mask,Regs.get_set_ne]

theorem init_trace (s t : Cpu) (pc : s.rip = t.rip) :
    Native.eventsFor (code .init) s = Native.eventsFor (code .init) t := by
  change [(s.rip,_,[])] = [(t.rip,_,[])]
  rw [pc]

structure Entry (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (u s : Cpu) : Prop where
  pc : s.rip = c.base + 1229#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Shifts.Progress l v y 0 (byteView s.mem)
  pointer : s.regs.get .r12 = Shifts.indices l v
  live : s.ms = none
  rights : Grants c .init s

theorem Entry.first (h : Entry c l v p y u s) : Cursor c l v p y u 0 (init s) := by
  obtain ⟨keep,pc,num,mem⟩ := init_effect s h.live
  refine ⟨?_,Blocks.sameImage h.image mem,h.bank.move keep ?_,?_,keep.2.2.2.1.trans h.pointer,?_,keep.2.2.2.2.2.2.2.trans h.live⟩
  · rw [pc,h.pc,BitVec.add_assoc]; rfl
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.progress
  · rw [num];rfl

theorem Entry.path (h : Entry c l v p y u s) :
    Path c s (Native.eventsFor (code .init) s) (init s) :=
  replay (c := c) .init _ h.pc h.image h.rights

#print axioms init_effect
#print axioms init_trace
#print axioms Entry.first
#print axioms Entry.path
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
