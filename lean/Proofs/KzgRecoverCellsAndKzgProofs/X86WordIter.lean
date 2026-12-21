import Proofs.KzgRecoverCellsAndKzgProofs.X86WordOps
import Proofs.BlsG1Neg.X86CopyMemory

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.WordLoop
open X86
open Crypto.X86_64 (byteView dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect eventsFor observes)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.BlsG1Neg.X86_64 (copiedMemory)

def src (b : Site) (s : Cpu) :=
  match b with
  | .one => s.regs.get .rcx
  | _ => s.regs.get .rsi

def dst (b : Site) (s : Cpu) :=
  match b with
  | .one => s.regs.get .rdx
  | .root => s.regs.get .r12
  | .lead => s.regs.get .rsi + 32#64
  | .stride => s.regs.get .rdi

def bytes : Site → Val
  | .one | .stride => 30
  | .root => 34
  | .lead => 31

def copied (b : Site) (s : Cpu) := execute (code b) s

theorem copy_effect (b : Site) (s : Cpu) (live : s.ms = none) :
    let t := copied b s
    FactorCall.Keep s t ∧ t.rip = s.rip + bytes b ∧
    t.regs.get .rcx = s.regs.get .rcx ∧
    t.mem = copiedMemory 4 s.mem (src b s) (dst b s) := by
  cases b <;> simp only [copied,code,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := exact live) only [load_word_effect,store_effect]
  all_goals simp (config := {decide := true}) [FactorCall.Keep,copiedMemory,src,dst,bytes,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

theorem copy_trace (b : Site) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (left : src b s = src b t)
    (right : dst b s = dst b t) :
    eventsFor (code b) s = eventsFor (code b) t := by
  cases b <;> simp only [src,dst] at left right
  all_goals simp only [code,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt) only [load_word_effect,store_effect]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,operandAccess,loadWord,
    storeQ,fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,left,right]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.WordLoop
