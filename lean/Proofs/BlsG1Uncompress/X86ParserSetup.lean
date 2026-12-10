import Proofs.BlsG1Uncompress.X86Layout
import Proofs.Poly1305.X86AeadCode

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

def parserSetup : List Instr := [leaWord .rdi .rsp 144 8, leaWord .rsi .rsp 0 4]

theorem parser_setup_code : (code.drop 98).take 2 = parserSetup := by decide +kernel

structure ParserSetup (s t : Cpu) : Prop where
  source : t.regs.get .rdi = s.regs.get .rsp + 144#64
  destination : t.regs.get .rsi = s.regs.get .rsp
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 12#64

theorem parser_setup_effect (s : Cpu) (live : s.ms = none) :
    ParserSetup s (execute parserSetup s) := by
  simp only [parserSetup, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_word_effect _ _ _ _ _ live, lea_word_effect _ _ _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same,
    BitVec.add_assoc, live]

end Crypto.BlsG1Uncompress.X86_64
