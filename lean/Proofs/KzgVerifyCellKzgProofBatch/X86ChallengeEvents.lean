import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeEffect

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open X86
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (lea_word_effect load_word_effect leaWord loadWord)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect observes)
attribute [local irreducible] X86.step

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

def events (s : Cpu) := eventsFor ops s

theorem Start.path (h : Start c l v u p ys ps s) : Path c s (events s) (cpu s) :=
  replay h.done h.access

theorem append (a b : List Instr) (s : Cpu) :
    eventsFor (a ++ b) s = eventsFor a s ++ eventsFor b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append,eventsFor,ih,execute,List.foldl_cons]

theorem first_trace (s t : Cpu) (a : s.ms = none) (b : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (work : s.regs.get .r15 = t.regs.get .r15) :
    eventsFor (header ++ setup) s = eventsFor (header ++ setup) t := by
  simp only [header,setup,List.cons_append,List.nil_append,eventsFor]
  simp (disch := first | exact a | exact b) only [store_effect,load_word_effect,lea_word_effect]
  simp (config := {decide := true}) [data,extra,observes,localAccesses,
    dataAccesses,operandAccess,storeQ,loadWord,leaWord,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Regs.get_set_ne,pc,sp,work]

theorem size_trace (s t : Cpu) (a : s.ms = none) (b : t.ms = none)
    (pc : s.rip = t.rip) (r : s.regs.get .rdi = t.regs.get .rdi)
    (w : s.regs.get .rsi = t.regs.get .rsi) :
    eventsFor size s = eventsFor size t := by
  simp only [size,eventsFor,multiply,keys,rows]
  rw [step_imulr _ _ _ _ a rfl rfl,step_imulr _ _ _ _ (by exact a) rfl rfl,
      step_lea _ _ _ (by exact a) rfl,step_imulr _ _ _ _ b rfl rfl,
      step_imulr _ _ _ _ (by exact b) rfl rfl,step_lea _ _ _ (by exact b) rfl]
  simp (config := {decide := true}) [data,extra,keys,rows,operand,slot,observes,localAccesses,
    dataAccesses,operandAccess,storeQ,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Regs.get_set_ne,pc,r,w]

#print axioms first_trace
#print axioms size_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
