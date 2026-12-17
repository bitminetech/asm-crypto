import Proofs.BlsG2Uncompress.X86Layout
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 20000

namespace Crypto.BlsG2Uncompress.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

def parserSetup (high : Bool) : List Instr :=
  [leaWord .rdi .rsp (if high then 288 else 336) 8,
   leaWord .rsi .rsp (if high then 48 else 0) (if high then 5 else 4)]

theorem parser_setup_code (adx high : Bool) :
    ((code adx).drop (if high then 166 else 171)).take 2 = parserSetup high := by
  cases adx <;> cases high <;> decide +kernel

structure ParserSetup (high : Bool) (s t : Cpu) : Prop where
  source : t.regs.get .rdi = s.regs.get .rsp + (if high then 288#64 else 336#64)
  destination : t.regs.get .rsi = s.regs.get .rsp + (if high then 48#64 else 0#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + (if high then 13#64 else 12#64)

theorem parser_setup_effect (high : Bool) (s : Cpu) (live : s.ms = none) :
    ParserSetup high s (execute (parserSetup high) s) := by
  simp only [parserSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  cases high <;> constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, live]

#print axioms parser_setup_code
#print axioms parser_setup_effect

end Crypto.BlsG2Uncompress.X86_64
