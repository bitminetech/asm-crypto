import Proofs.BlsG1Add.X86Code

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsG1Add.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeExtra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let hasRex := 0x40 ≤ first && first ≤ 0x4f
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  let size : Size := if rex.testBit 3 then .q else .d
  match opcode with
  | 0x75 => return .jcc .ne (← immediate bytes 1)
  | 0x85 =>
    let f ← fields bytes rex
    return .bin .test size f.rm (.reg f.r)
  | 0x0f =>
    let second ← byte bytes
    let f ← fields bytes rex
    match second, f.rm with
    | 0x44, .reg src => return .cmov .e size f.r (.reg src)
    | 0x45, .reg src => return .cmov .ne size f.r (.reg src)
    | _, _ => failure
  | _ => failure

def decodeSelectChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.BlsG1Double.X86_64.decodeChunk bytes).orElse fun _ => do
    let (op, len) ← (decodeExtra bytes).run 0
    return ⟨op, len⟩

def selector : List Instr := (x86SelectInstructions.mapM decodeSelectChunk).getD []

theorem exact_selector : x86SelectInstructions.mapM decodeSelectChunk = some selector ∧
    selector.length = x86SelectInstructions.length := by decide +kernel

def indexAddress (base : GPR) (disp : BitVec 64 := 0) : Ea :=
  { base := some base, index := some .rdi, disp }

def indexedLoad (dst base : GPR) (disp : BitVec 64) (n : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem (indexAddress base disp)), n⟩

def checkedLoop : List Instr :=
  [indexedLoad .rax .r13 576 8, indexedLoad .rcx .r13 288 8, indexedLoad .rdx .r13 0 5,
   ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩, ⟨.cmov .ne .q .rdx (.reg .rcx), 4⟩,
   ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩, ⟨.cmov .ne .q .rax (.reg .rdx), 4⟩,
   indexedLoad .rcx .rbx 0 4, ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩,
   ⟨.cmov .ne .q .rax (.reg .rcx), 4⟩,
   indexedLoad .rcx .rbp 0 5, ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.cmov .ne .q .rax (.reg .rcx), 4⟩,
   ⟨.mov .q (.mem (indexAddress .r12)) (.reg .rax), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 8), 4⟩,
   ⟨.bin .sub .q (.reg .r14) (.imm 1), 4⟩, ⟨.jcc .ne (-72#64), 2⟩]

def selectorAfter (off : Nat) : List Instr → List Instr
  | [] => []
  | instr :: rest =>
    if off = 0 then instr :: rest else
    if instr.len ≤ off then selectorAfter (off - instr.len) rest else []

theorem selector_loop_code :
    (selectorAfter 551 selector).take checkedLoop.length = checkedLoop := by decide +kernel

end Crypto.BlsG1Add.X86_64
