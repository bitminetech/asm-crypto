import Models.X86SHA256Decode
import Models.X86SHA256SHAImage

namespace Crypto.X86_64.SHA
open X86

private def xmm (r : GPR) : XmmReg := XmmReg.all[r.index.val]!

/-- ModR/M fields are shared with the scalar decoder. An XMM operand uses the
same extension bits as the corresponding GPR field. -/
private def extension (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let prefixed := first == 0x66 || first == 0xf3
  let lead ← if prefixed then byte bytes else pure first
  let hasRex := lead ≥ 0x40 && lead < 0x50
  let rex := if hasRex then lead - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure lead
  if !prefixed && (opcode == 0x85 || opcode == 0x88) then
    let f ← fields bytes rex
    if opcode == 0x85 then
      return .bin .test (if rex ≥ 8 then .q else .d) f.rm (.reg f.r)
    guard (f.rm.isMem && (hasRex || f.r.index.val < 4))
    return .mov .b f.rm (.reg f.r)
  guard (opcode == 0x0f && rex < 8)
  let second ← byte bytes
  if prefixed && (second == 0x6f || second == 0x7f) then
    let k := if first == 0x66 then VMovKind.dqa else .dqu
    let f ← fields bytes rex
    match f.rm with
    | .reg r => return if second == 0x6f then .vmov k (xmm f.r) (xmm r) else .vmov k (xmm r) (xmm f.r)
    | .mem ea => return if second == 0x6f then .vload k (xmm f.r) ea else .vstore k ea (xmm f.r)
    | _ => failure
  let code ← if second == 0x38 || second == 0x3a then byte bytes else pure second
  let f ← fields bytes rex
  let .reg r := f.rm | failure
  let dst := xmm f.r
  let src := xmm r
  match second, code, first with
  | 0x38, 0xcb, _ => guard (!prefixed); return .vsha .rnds2 dst src
  | 0x38, 0xcc, _ => guard (!prefixed); return .vsha .msg1 dst src
  | 0x38, 0xcd, _ => guard (!prefixed); return .vsha .msg2 dst src
  | 0x38, 0x00, 0x66 => return .vshufb dst src
  | 0x3a, 0x0f, 0x66 => return .valignr dst src (BitVec.ofNat 8 (← byte bytes))
  | 0x6c, 0x6c, 0x66 => return .vbin .unpcklq dst src
  | 0x6d, 0x6d, 0x66 => return .vbin .unpckhq dst src
  | 0x70, 0x70, 0x66 => return .vshuf .d dst src (BitVec.ofNat 8 (← byte bytes))
  | 0xef, 0xef, 0x66 => return .vbin .xor dst src
  | 0xfe, 0xfe, 0x66 => return .vbin .addd dst src
  | _, _, _ => failure

def decodeAt (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  (do
    let (op, stop) ← (extension bytes).run offset
    guard (offset < stop && stop - offset ≤ 15)
    return ⟨op, stop - offset⟩) <|> Crypto.X86_64.decodeAt bytes offset

def fetch (base : Val) (s : Cpu) : Option Instr := do
  let offset := (s.rip - base).toNat
  guard (offset < functionBytes)
  let instruction ← decodeAt image offset
  guard (offset + instruction.len ≤ functionBytes)
  guard ((List.range instruction.len).all fun j =>
    s.mem.read (s.rip + BitVec.ofNat 64 j) == image[offset + j]!.toBitVec)
  return instruction

def stepLoaded (base : Val) (s : Cpu) : Option Cpu := do
  guard (!s.stopped)
  return X86.step (← fetch base s) s

def instructionOffsets : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel + 1, offset =>
    if offset == functionBytes then some [] else do
      let i ← decodeAt image offset
      let rest ← instructionOffsets fuel (offset + i.len)
      return offset :: rest

theorem image_decodes : (instructionOffsets functionBytes 0).isSome = true := by decide +kernel

private def directTarget (next : Nat) (displacement : Val) : Nat :=
  (BitVec.ofNat 64 next + displacement).toNat

private def controlClosed (offsets : List Nat) (offset : Nat) : Bool :=
  match decodeAt image offset with
  | none => false
  | some i =>
    let next := offset + i.len
    match i.op with
    | .ret => next == functionBytes
    | .jmp (.rel disp) => offsets.contains (directTarget next disp)
    | .jcc _ disp => offsets.contains next && offsets.contains (directTarget next disp)
    | .mov .. | .movx .. | .lea .. | .bin .. | .un .. | .shift .. | .bswap .. |
      .vload .. | .vstore .. | .vbin .. | .vmov .. | .vshuf .. | .vshufb .. |
      .valignr .. | .vsha .. => offsets.contains next
    | _ => false

/-- The decoded accelerated image is a leaf and every direct branch stays in
the recorded instruction starts. The only exit is the final RET. -/
theorem image_control_closed :
    ((instructionOffsets functionBytes 0).map
      (fun offsets => offsets.all (controlClosed offsets))) = some true := by decide +kernel

end Crypto.X86_64.SHA
