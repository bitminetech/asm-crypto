import Models.ChaCha20Image
import Proofs.Keccak256.X86Code

namespace Crypto.ChaCha20.X86_64

open X86 Crypto.HMACSHA256
open Crypto.X86_64 (ByteReader byte fields)

private def xmm (i : Nat) : XmmReg := XmmReg.all[i]!

/-- The SSE2 forms used by the ChaCha20 block, including the explicit
memory operands. The resulting operations execute in the pinned x86 model. -/
private def vectorOp (bytes : Array UInt8) : ByteReader Op := do
  let mandatory ← byte bytes
  guard (mandatory = 0x66 ∨ mandatory = 0xf3)
  guard ((← byte bytes) = 0x0f)
  let opcode ← byte bytes
  let f ← fields bytes 0
  let dst := xmm f.ext
  match mandatory, opcode, f.rm with
  | 0xf3, 0x6f, .mem ea => return .vload .dqu dst ea
  | 0xf3, 0x7f, .mem ea => return .vstore .dqu ea dst
  | 0xf3, 0x7e, .mem ea => return .vmovgld .q dst ea
  | 0x66, 0x6e, .mem ea => return .vmovgld .d dst ea
  | 0x66, 0x6e, .reg src => return .vmovg true .d dst src
  | 0x66, 0x6f, .reg src => return .vmov .dqa dst (xmm src.index.val)
  | 0x66, 0xfe, .reg src => return .vbin .addd dst (xmm src.index.val)
  | 0x66, 0xef, .reg src => return .vbin .xor dst (xmm src.index.val)
  | 0x66, 0xeb, .reg src => return .vbin .or dst (xmm src.index.val)
  | 0x66, 0x70, .reg src => return .vshuf .d dst (xmm src.index.val) (BitVec.ofNat 8 (← byte bytes))
  | 0x66, 0x72, .reg r =>
    guard (f.ext = 2 ∨ f.ext = 6)
    return .vshifti (if f.ext = 6 then .sll else .srl) .w32 (xmm r.index.val)
      (BitVec.ofNat 8 (← byte bytes))
  | 0x66, 0x73, .reg r =>
    guard (f.ext = 7)
    return .vshiftdq true (xmm r.index.val) (BitVec.ofNat 8 (← byte bytes))
  | _, _, _ => failure

private def scalarOp (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let rex := if first ≥ 0x40 && first ≤ 0x4f then first - 0x40 else 0
  let opcode ← if first ≥ 0x40 && first ≤ 0x4f then byte bytes else pure first
  let f ← fields bytes rex
  match opcode with
  | 0x85 => return .bin .test (if rex ≥ 8 then .q else .d) f.rm (.reg f.r)
  | 0x32 =>
    guard (f.r == .rax && f.rm.isMem)
    return .bin .xor .b (.reg .rax) f.rm
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.Keccak256.X86_64.decodeChunk bytes then return i
  let (op, len) ← (vectorOp bytes <|> scalarOp bytes).run 0
  return ⟨op, len⟩

def blockCode : Option (List (Nat × Instr)) :=
  Crypto.Keccak256.decodeSequence decodeChunk Instr.len blockSize 0 blockInstructions

def xorCode : Option (List (Nat × Instr)) :=
  Crypto.Keccak256.decodeSequence decodeChunk Instr.len xorSize 0 xorInstructions

private def blockFlow (offset : Nat) (i : Instr) : Option Flow :=
  match i.op with
  | .vload .. | .vstore .. | .vmovg .. | .vmovgld .. | .vmov .. |
    .vbin .. | .vshifti .. | .vshiftdq .. | .vshuf .. | .movx .. => some .next
  | _ => Crypto.Keccak256.X86_64.instructionFlow offset i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem block_layout : Crypto.Keccak256.leafLayout blockCode blockFlow 0x17e = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem xor_layout :
    let routine : Routine := ⟨xorOffset, xorInstructions.foldl (· ++ ·) #[]⟩
    checkedLayout routine (fun offset => do
      let i ← Crypto.Keccak256.instructionAt xorCode offset
      let target (d : Val) := routine.offset + offset + i.len + d.toInt
      let flow ← match i.op with
        | .call (.rel d) => some (.call (target d))
        | _ => blockFlow (xorOffset + offset) i
      return (i.len, flow)) [(0x31, blockOffset)] 0x8b = true :=
  by decide +kernel

end Crypto.ChaCha20.X86_64
