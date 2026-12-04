import Models.SHA512InitImage
import Proofs.Poly1305.ARM64Replay
import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.SHA512

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

def ARM64Ops : List Arm64.Instr :=
  [.adr false .x9 0x820#64, .ldp .W64 false .x10 .x11 (.Offset .x9 0),
   .stp .W64 .x10 .x11 (.Offset .x0 0), .ldp .W64 false .x10 .x11 (.Offset .x9 16),
   .stp .W64 .x10 .x11 (.Offset .x0 16), .ldp .W64 false .x10 .x11 (.Offset .x9 32),
   .stp .W64 .x10 .x11 (.Offset .x0 32), .ldp .W64 false .x10 .x11 (.Offset .x9 48),
   .stp .W64 .x10 .x11 (.Offset .x0 48), .str .W64 .xzr (.Offset .x0 64),
   .moveWide .W64 .MOVZ .x0 0#16 0, .ret .lr]

set_option maxRecDepth 8192 in
theorem arm64_decode : checkStraightLine (routineImage ARM64Code) 0 ARM64Ops = true := by decide +kernel

def x86Copy (i : Fin 8) : List X86.Instr :=
  let offset := BitVec.ofNat 64 (8 * i.val)
  let size := if i.val = 0 then 3 else 4
  [⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := offset}), size⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := offset}) (.reg .rax), size⟩]

def x86Ops : List X86.Instr :=
  [⟨.lea .q .rsi {ripRel := true, disp := 0x939#64}, 7⟩] ++
  (List.finRange 8).flatMap x86Copy ++
  [⟨.mov .q (.mem {base := some .rdi, disp := 64#64}) (.imm 0#64), 8⟩,
   ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩, ⟨.ret, 1⟩]

set_option maxRecDepth 8192 in
theorem x86_decode : X86Code.mapM (fun bytes => Crypto.X86_64.decodeAt bytes 0) = some x86Ops := by decide +kernel

private def rvOp (op : Crypto.RISCV64.Op) (width : Nat) : Crypto.Poly1305.RISCV64.Op :=
  .core (.core (.scalar ⟨op, width⟩))

def rvCopy (i : Fin 8) : List Crypto.Poly1305.RISCV64.Op :=
  let offset := BitVec.ofNat 64 (8 * i.val)
  [rvOp (.load .double 6 5 offset) 4, rvOp (.store .double 6 10 offset) 4]

def rvOps : List Crypto.Poly1305.RISCV64.Op :=
  [rvOp (.auipc 5 0x1000#64) 4, rvOp (.addi 5 5 (-0x520#64)) 4] ++
  (List.finRange 8).flatMap rvCopy ++
  [rvOp (.store .double 0 10 64#64) 4, rvOp (.addi 10 0 0#64) 2, rvOp .ret 2]

set_option maxRecDepth 8192 in
theorem rv_decode : RISCV64Code.mapM Crypto.Poly1305.RISCV64.decodeChunk = some rvOps := by decide +kernel

#print axioms arm64_decode
#print axioms x86_decode
#print axioms rv_decode

end Crypto.SHA512
