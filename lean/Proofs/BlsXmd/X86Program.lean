import Proofs.BlsXmd.X86Replay

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64 (linear)
open Crypto.Poly1305.X86_64 (scalarShape)

def shaCall (image : Image) (ret : Nat) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (image.artifact.shaDelta - ret))), 5⟩

def jumpWorker : Instr := ⟨.call (.rel (-6399#64)), 5⟩

def enterWorker : List Instr :=
  callerEnter 24#64 4

def capture : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r12) (.mem {base := some .rdx}), 3⟩,
   ⟨.lea .q .r13 {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.lea .q .r14 {base := some .r8, disp := 24#64}, 4⟩]

def initOutput : List Instr :=
  [⟨.mov .q (.mem {base := some .r8, disp := 8#64}) (.imm 24#64), 8⟩,
   ⟨.mov .q (.mem {base := some .r8, disp := 16#64}) (.reg .r12), 4⟩]

def readTag : List Instr :=
  [⟨.mov .q (.reg .r15) (.mem {base := some .rsi, disp := 8#64}), 4⟩,
   ⟨.bin .add .q (.reg .r15) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 16#64}), 4⟩]

def compareTag : List Instr :=
  [⟨.bin .cmp .q (.reg .r8) (.imm 255#64), 7⟩,
   ⟨.jcc .be 76#64, 2⟩]

def loadPrefix : List Instr :=
  [⟨.lea .q .rdi {base := some .r13, disp := 360#64}, 7⟩,
   ⟨.lea .q .rsi {ripRel := true, disp := 48382#64}, 7⟩,
   ⟨.mov .d (.reg .rcx) (.imm 17#64), 5⟩]

def longArgs : List Instr :=
  [⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩]

def oversizeLength : List Instr :=
  [⟨.lea .q .rdx {base := some .r8, disp := 17#64}, 4⟩]

def packet : List Instr :=
  [⟨.lea .q .rdi {base := some .r13, disp := 336#64}, 7⟩,
   ⟨.lea .q .rax {base := some .rdx, disp := 24#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 8#64}) (.imm 24#64), 8⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 16#64}) (.reg .rdx), 4⟩]

def longDest : List Instr :=
  [⟨.lea .q .rsi {base := some .r13, disp := 64#64}, 4⟩]

def longDone : List Instr :=
  [⟨.mov .d (.reg .r8) (.imm 32#64), 6⟩,
   ⟨.jmp (.rel 12#64), 2⟩]

def shortArgs : List Instr :=
  [⟨.lea .q .rdi {base := some .r13, disp := 64#64}, 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r15), 3⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩]

def sealTag : List Instr :=
  [⟨.mov .b (.mem {base := some .r13, index := some .r8, disp := 64#64}) (.reg .r8), 5⟩,
   ⟨.bin .add .q (.reg .r8) (.imm 1#64), 4⟩,
   ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩]

def zeroArgs : List Instr :=
  [⟨.lea .q .rcx {base := some .r13, disp := 360#64}, 7⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def zeroPad : List Instr :=
  [⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩]

def messageArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8#64}), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 16#64}), 4⟩]

def putLength : List Instr :=
  [⟨.mov .d (.reg .rax) (.reg .r12), 3⟩,
   ⟨.shift .shr .d (.reg .rax) (.imm8 8#8), 3⟩,
   ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩,
   ⟨.mov .b (.mem {base := some .rdi, disp := 1#64}) (.reg .r12), 4⟩,
   ⟨.mov .b (.mem {base := some .rdi, disp := 2#64}) (.imm 0#64), 4⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 3#64), 4⟩]

def suffixArgs : List Instr :=
  [⟨.lea .q .rsi {base := some .r13, disp := 64#64}, 4⟩,
   ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩]

def measured : List Instr :=
  [⟨.lea .q .rax {base := some .r13, disp := 360#64}, 7⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rdi), 3⟩,
   ⟨.bin .sub .q (.reg .rdx) (.reg .rax), 3⟩]

def seedDest : List Instr :=
  [⟨.lea .q .rsi {base := some .r13}, 4⟩]

def seedArgs : List Instr :=
  [⟨.lea .q .rcx {base := some .r13}, 4⟩,
   ⟨.lea .q .rdx {base := some .r13, disp := 360#64}, 7⟩]

def moveSeed : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.lea .q .rdx {base := some .rdx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.lea .q .rdx {base := some .rdx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.lea .q .rdx {base := some .rdx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩,
   ⟨.lea .q .rcx {base := some .rcx, disp := 8#64}, 4⟩,
   ⟨.lea .q .rdx {base := some .rdx, disp := 8#64}, 4⟩]

def counters : List Instr :=
  [⟨.mov .q (.mem {base := some .rsp}) (.imm 1#64), 8⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8#64}) (.imm 0#64), 9⟩]

def putIndex : List Instr :=
  [⟨.lea .q .rdi {base := some .r13, disp := 392#64}, 7⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩,
   ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rdi) (.imm 1#64), 4⟩]

def roundDest : List Instr :=
  [⟨.lea .q .rsi {base := some .r13, disp := 32#64}, 4⟩]

def remaining : List Instr :=
  [⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 8#64}), 5⟩,
   ⟨.mov .d (.reg .rax) (.imm 32#64), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩]

def outputArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8#64}), 5⟩,
   ⟨.bin .add .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.lea .q .rsi {base := some .r13, disp := 32#64}, 4⟩,
   ⟨.bin .add .q (.mem {base := some .rsp, disp := 8#64}) (.reg .rcx), 5⟩]

def finished : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8#64}) (.reg .r12), 5⟩,
   ⟨.jcc .ae 70#64, 2⟩]

def increase : List Instr :=
  [⟨.bin .add .q (.mem {base := some .rsp}) (.imm 1#64), 5⟩]

def mixWords : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .r13}), 4⟩,
   ⟨.bin .xor .q (.reg .rax) (.mem {base := some .r13, disp := 32#64}), 4⟩,
   ⟨.mov .q (.mem {base := some .r13, disp := 360#64}) (.reg .rax), 7⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 8#64}), 4⟩,
   ⟨.bin .xor .q (.reg .rax) (.mem {base := some .r13, disp := 40#64}), 4⟩,
   ⟨.mov .q (.mem {base := some .r13, disp := 368#64}) (.reg .rax), 7⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16#64}), 4⟩,
   ⟨.bin .xor .q (.reg .rax) (.mem {base := some .r13, disp := 48#64}), 4⟩,
   ⟨.mov .q (.mem {base := some .r13, disp := 376#64}) (.reg .rax), 7⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 24#64}), 4⟩,
   ⟨.bin .xor .q (.reg .rax) (.mem {base := some .r13, disp := 56#64}), 4⟩,
   ⟨.mov .q (.mem {base := some .r13, disp := 384#64}) (.reg .rax), 7⟩]

def again : List Instr :=
  [⟨.jmp (.rel (-190#64)), 5⟩]

def success : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩]

def exitWorker : List Instr :=
  returnCode 24#64 4

def enterOuter : List Instr :=
  callerEnter 8#64 4

def checkLength : List Instr :=
  [⟨.mov .q (.reg .r15) (.mem {base := some .rdx}), 3⟩,
   ⟨.bin .cmp .q (.reg .r15) (.imm 8160#64), 7⟩,
   ⟨.jcc .a 52#64, 2⟩]

def checkInputs : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16#64}), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi, disp := 16#64}), 4⟩,
   ⟨.jcc .b 62#64, 2⟩]

def checkFixed : List Instr :=
  [⟨.bin .add .q (.reg .rax) (.imm 4096#64), 6⟩,
   ⟨.jcc .b 54#64, 2⟩]

def checkWork : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
   ⟨.jcc .b 49#64, 2⟩]

def checkUniform : List Instr :=
  [⟨.lea .q .rax {base := some .r15, disp := 24#64}, 4⟩,
   ⟨.bin .cmp .q (.mem {base := some .r8}) (.reg .rax), 3⟩,
   ⟨.jcc .b 40#64, 2⟩]

def exitOuter : List Instr :=
  returnCode 8#64 4

def badLength : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 11#64), 5⟩]

def noSpace : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 1#64), 5⟩]

def program : Section → List Instr
  | .worker image => enterWorker ++ capture ++ initOutput ++ readTag ++
    compareTag ++ loadPrefix ++ [copyByte] ++ longArgs ++
    [copyByte] ++ oversizeLength ++ packet ++ longDest ++
    [shaCall image 128] ++ longDone ++ shortArgs ++ [copyByte] ++
    sealTag ++ zeroArgs ++ zeroPad ++ messageArgs ++
    [copyByte] ++ putLength ++ suffixArgs ++ [copyByte] ++
    measured ++ packet ++ seedDest ++ [shaCall image 318] ++
    seedArgs ++ moveSeed ++ counters ++ putIndex ++
    suffixArgs ++ [copyByte] ++ measured ++ packet ++
    roundDest ++ [shaCall image 476] ++ remaining ++ [selectCount] ++
    outputArgs ++ [copyByte] ++ finished ++ increase ++
    mixWords ++ again ++ success ++ exitWorker
  | .wrapper => enterOuter ++ checkLength ++ checkInputs ++ checkFixed ++
    checkWork ++ checkUniform ++ [jumpWorker] ++ exitOuter ++
    badLength ++ exitOuter ++ noSpace ++ exitOuter

def tape : Nat → List Instr → List (Nat × Instr)
  | _, [] => []
  | start, i :: rest => (start, i) :: tape (start + i.len) rest

def decoded (part : Section) :=
  Crypto.Keccak256.decodeSequence decodeChunk Instr.len (byteLength (chunks part)) 0 (chunks part)

def instructionAt (part : Section) :=
  Crypto.Keccak256.instructionAt (some (tape 0 (program part)))

theorem verified_outer : decoded .wrapper = some (tape 0 (program .wrapper)) := by decide +kernel

set_option maxHeartbeats 32000000 in
theorem verified_worker (image : Image) :
    decoded (.worker image) = some (tape 0 (program (.worker image))) := by
  cases image <;> decide +kernel

theorem decode_at_eq (part : Section) (off : Nat) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks part) off = instructionAt part off := by
  change Crypto.Keccak256.instructionAt (decoded part) off = _
  cases part with
  | wrapper => rw [verified_outer]; rfl
  | worker i => rw [verified_worker]; rfl

#print axioms verified_outer
#print axioms verified_worker
#print axioms decode_at_eq

end Crypto.BlsXmd.X86_64
