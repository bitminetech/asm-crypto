import Proofs.Poly1305.X86CallerFrame

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)

def wrapperSetup : List Instr := callerEnter 216#64 7 ++
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]

def updateArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩]

def finalArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩]

def wrapperRestore : List Instr := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 216#64 7

end Crypto.SHA512Block.X86_64
