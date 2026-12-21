import Proofs.KzgVerifyCellKzgProofBatch.X86PacketPoints

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect leaWord lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}

def twistArgs (s : Cpu) := execute (code .twist) s

theorem twistArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := twistArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 15#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .rbx + 1179648#64 ∧
    t.regs.get .rsi = s.regs.get .r12 + 584#64 := by
  simp only [twistArgs,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc]

theorem twistArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    Native.eventsFor (code .twist) s = Native.eventsFor (code .twist) t := by
  change Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .twist) s =
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .twist) t
  simp (disch := first | exact ls | exact lt) only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor,lea_word_effect]
  simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,leaWord,pc]

#print axioms twistArgs_effect
#print axioms twistArgs_trace

def checkArgs (s : Cpu) := execute (code .check) s

theorem checkArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := checkArgs s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 18#64 ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .rdi = s.regs.get .r12 ∧
    t.regs.get .rsi = s.regs.get .r15 + 269864#64 ∧
    t.regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp + 256#64) := by
  simp only [checkArgs,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [lea_word_effect,step_mov_reg_reg,load_word_effect]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc,Cpu.getReg,Value.trunc_q,Value.writeView_q]

theorem checkArgs_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .check) s = Native.eventsFor (code .check) t := by
  change Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .check) s =
    Crypto.Kzg.CellChallenge.X86_64.eventsFor (code .check) t
  simp (disch := first | exact ls | exact lt | rfl) only [code,Crypto.Kzg.CellChallenge.X86_64.eventsFor,
    step_mov_reg_reg,lea_word_effect]
  simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,leaWord,loadWord,operandAccess,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,pc,sp]

#print axioms checkArgs_effect
#print axioms checkArgs_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
