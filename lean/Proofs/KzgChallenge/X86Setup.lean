import Proofs.KzgChallenge.X86Fragments
import Proofs.HMACSHA256.X86Frame
import Proofs.HMACSHA256.X86Return
import Proofs.X86_64.WordExecution

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (decodeRange runRange saveCode enteredFrame enter_frame
  entered_frame_register entered_frame_stack entered_frame_pc entered_frame_live
  returnCode restoredState return_run q_trunc)

theorem save_decoded (image : Image) :
    decodeRange (routine image.linked) 0 7 = some (saveCode .key) := by
  cases image <;> decide +kernel

theorem save_run (image : Image) (s : Cpu) (live : s.ms = none) :
    runRange (routine image.linked) 0 7 s = some (enteredFrame .key s) := by
  have effect := enter_frame .key s live
  simpa only [runRange, Crypto.HMACSHA256.X86_64.prologue_decoded, save_decoded] using effect

theorem return_decoded :
    decodedFragment .exit = returnCode 8#64 4 := by
  decide +kernel

theorem exit_run (s : Cpu) (live : s.ms = none)
    (valid : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true) :
    X86.run (decodedFragment .exit) s = restoredState s 8#64 4 := by
  rw [return_decoded]
  exact return_run _ _ _ live (by simpa [BitVec.add_assoc] using valid)

def metadataCode : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩,
   ⟨.lea .q .r13 {base := some .rdx, disp := 8#64}, 4⟩,
   ⟨.mov .q (.mem { base := some .r13 }) (.imm 131200#64), 8⟩,
   ⟨.mov .q (.mem { base := some .r13, disp := 8#64 }) (.imm 24#64), 8⟩,
   ⟨.mov .q (.mem { base := some .r13, disp := 16#64 }) (.imm 131152#64), 8⟩]

theorem metadata_decoded (image : Image) :
    decodeRange (routine image.linked) 27 7 = some metadataCode := by
  cases image <;> decide +kernel

def savedArguments (s : Cpu) : Cpu :=
  { s with
    regs := (((s.regs.set .rbx (s.regs.get .rcx)).set .rbp (s.regs.get .rdi)).set .r12
      (s.regs.get .rsi)).set .r13 (s.regs.get .rdx + 8#64)
    rip := s.rip + 13#64 }

def writeMetadata (s : Cpu) : Cpu :=
  let p := s.regs.get .r13
  { s with
    mem := ((s.mem.writeSize .q p 131200#64).writeSize .q (p + 8#64) 24#64).writeSize .q
      (p + 16#64) 131152#64
    rip := s.rip + 24#64 }

theorem move_q (s : Cpu) (dst src : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      { s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, q_trunc]

theorem store_imm_q (s : Cpu) (reg : GPR) (off val : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some reg, disp := off}) (.imm val), len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get reg + off) val, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, q_trunc]

theorem lea_q (s : Cpu) (dst base : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst {base := some base, disp := off}, len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get base + off), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem saved_arguments (s : Cpu) (live : s.ms = none) :
    X86.run (metadataCode.take 4) s = savedArguments s := by
  simp only [metadataCode, List.take, X86.run, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [move_q, lea_q]
  simp (config := {decide := true}) [savedArguments, Regs.get_set_ne, BitVec.add_assoc]

theorem metadata_stores (s : Cpu) (live : s.ms = none) :
    X86.run (metadataCode.drop 4) s = writeMetadata s := by
  simp only [metadataCode, List.drop, X86.run, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [store_imm_q]
  simp [writeMetadata, BitVec.add_assoc]

theorem metadata_run (s : Cpu) (live : s.ms = none) :
    X86.run metadataCode s = writeMetadata (savedArguments s) := by
  rw [show metadataCode = metadataCode.take 4 ++ metadataCode.drop 4 by rfl]
  change X86.run (metadataCode.drop 4) (X86.run (metadataCode.take 4) s) = _
  rw [saved_arguments _ live]
  exact metadata_stores _ live

def domainBase (base : Val) : Val :=
  base + 0x4948#64

def domainCode : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem { ripRel := true, disp := 0x4901#64 }), 7⟩,
   ⟨.mov .q (.mem { base := some .r13, disp := 24#64 }) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem { ripRel := true, disp := 0x48fe#64 }), 7⟩,
   ⟨.mov .q (.mem { base := some .r13, disp := 32#64 }) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem { base := some .r13, disp := 40#64 }) (.imm 0#64), 8⟩,
   ⟨.mov .q (.reg .rax) (.imm 0x0010000000000000#64), 10⟩,
   ⟨.mov .q (.mem { base := some .r13, disp := 48#64 }) (.reg .rax), 4⟩]

theorem domain_decoded (image : Image) :
    decodeRange (routine image.linked) 64 7 = some domainCode := by
  cases image <;> decide +kernel

theorem domain_relocates (base : Val) :
    base + 71#64 + 0x4901#64 = domainBase base ∧
    base + 82#64 + 0x48fe#64 = domainBase base + 8#64 := by
  constructor <;> unfold domainBase <;> simp only [BitVec.add_assoc] <;> rfl

def blobArguments : List Instr :=
  [⟨.lea .q .rdi { base := some .r13, disp := 56#64 }, 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .d (.reg .rcx) (.imm 131072#64), 5⟩]

def commitmentArguments : List Instr :=
  [⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩, ⟨.mov .d (.reg .rcx) (.imm 48#64), 5⟩]

def digestArguments : List Instr :=
  [⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.lea .q .rdi { base := some .r13, disp := 131200#64 }, 7⟩]

def calleeArguments (source : GPR) : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg source), 3⟩,
   ⟨.lea .q .rsi { base := some .r13, disp := 131200#64 }, 7⟩]

theorem blob_arguments_decoded (image : Image) :
    decodeRange (routine image.linked) 108 3 = some blobArguments := by
  cases image <;> decide +kernel

theorem commitment_arguments_decoded : decodedFragment .commitment = commitmentArguments := by
  decide +kernel

theorem sha_arguments_decoded : decodedFragment .hashArgs = calleeArguments .r13 := by
  decide +kernel

theorem digest_arguments_decoded : decodedFragment .digestArgs = digestArguments := by
  decide +kernel

theorem callee_argument_effect (s : Cpu) (source : GPR) (live : s.ms = none) :
    X86.run (calleeArguments source) s =
      { s with
        regs := (s.regs.set .rdi (s.regs.get source)).set .rsi (s.regs.get .r13 + 131200#64)
        rip := s.rip + 10#64 } := by
  simp only [X86.run, calleeArguments, List.foldl_cons, List.foldl_nil, move_q _ _ _ _ live]
  rw [lea_q _ .rsi .r13 131200#64 7 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]

theorem digest_argument_effect (s : Cpu) (live : s.ms = none) :
    X86.run digestArguments s =
      { s with
        regs := (s.regs.set .rsi (s.regs.get .rbx)).set .rdi (s.regs.get .r13 + 131200#64)
        rip := s.rip + 10#64 } := by
  simp only [X86.run, digestArguments, List.foldl_cons, List.foldl_nil, move_q _ _ _ _ live]
  rw [lea_q _ .rdi .r13 131200#64 7 (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]

theorem load_rip_q (s : Cpu) (dst : GPR) (off : Val) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.mem {ripRel := true, disp := off}), 7⟩ s =
      {s with regs := s.regs.set dst (s.mem.readSize .q (s.rip + 7#64 + off)), rip := s.rip + 7#64} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView, Ea.addr, Ea.offset, q_trunc]

theorem store_reg_q (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some dst, disp := off}) (.reg src), len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get dst + off) (s.regs.get src), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

theorem move_imm_q (s : Cpu) (dst : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.imm value), len⟩ s =
      {s with regs := s.regs.set dst value, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, q_trunc]

def domainLowWord : Val := 0x4556424f4c425346#64
def domainHighWord : Val := 0x5f31565f59464952#64
def blobSizeWord : Val := 0x0010000000000000#64

def writtenDomain (s : Cpu) : Cpu :=
  let p := s.regs.get .r13
  let m := ((s.mem.writeSize .q (p + 24#64) domainLowWord).writeSize .q (p + 32#64) domainHighWord)
  { s with
    mem := (m.writeSize .q (p + 40#64) 0#64).writeSize .q (p + 48#64) blobSizeWord
    regs := s.regs.set .rax blobSizeWord
    rip := s.rip + 44#64 }

set_option maxRecDepth 8192 in
theorem domain_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = base + 64#64)
    (lo : s.mem.readSize .q (domainBase base) = domainLowWord)
    (hi : (s.mem.writeSize .q (s.regs.get .r13 + 24#64) domainLowWord).readSize .q (domainBase base + 8#64) =
      domainHighWord) :
    X86.run domainCode s = writtenDomain s := by
  simp only [domainCode, X86.run, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [load_rip_q, store_reg_q, store_imm_q, move_imm_q]
  have placeL : s.rip + 7#64 + 0x4901#64 = domainBase base := by
    rw [pc]
    simpa only [BitVec.add_assoc] using (domain_relocates base).1
  have placeH : s.rip + 7#64 + 4#64 + 7#64 + 0x48fe#64 = domainBase base + 8#64 := by
    rw [pc]
    simpa only [BitVec.add_assoc] using (domain_relocates base).2
  rw [placeL, lo, placeH]
  simp (config := {decide := true}) [writtenDomain, Regs.get_set_ne, Regs.get_set_same, hi,
    blobSizeWord, BitVec.add_assoc]

def callTarget (image : Image) (base : Val) (hash : Bool) : Val :=
  base + BitVec.ofInt 64 (if hash then image.linked.shaOffset else image.linked.digestOffset)

theorem call_effect (image : Image) (base : Val) (hash : Bool) (s : Cpu)
    (pc : s.rip = base + (if hash then 142#64 else 157#64))
    (live : s.ms = none) (valid : canonical (callTarget image base hash) = true) :
    step (callInstruction ((if hash then image.linked.shaOffset else image.linked.digestOffset) -
      (if hash then 147 else 162))) s =
      (s.push .q (s.rip + 5#64)).setRip (callTarget image base hash) := by
  have destination : s.rip + 5#64 + BitVec.ofInt 64 ((if hash then image.linked.shaOffset else
      image.linked.digestOffset) - (if hash then 147 else 162)) = callTarget image base hash := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    cases hash <;> cases image <;> rfl
  have can : canonical (s.rip + 5#64 + BitVec.ofInt 64 ((if hash then image.linked.shaOffset else
      image.linked.digestOffset) - (if hash then 147 else 162))) = true := destination ▸ valid
  rw [callInstruction, Crypto.HMACSHA256.X86_64.direct_call _ _ live can, destination]

theorem move_imm_d (s : Cpu) (dst : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg dst) (.imm value), len⟩ s =
      {s with regs := s.regs.set dst ((value.setWidth 32).setWidth 64), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Crypto.X86_64.trunc32]

def readyBlob (s : Cpu) : Cpu :=
  { s with
    regs := ((s.regs.set .rdi (s.regs.get .r13 + 56#64)).set .rsi (s.regs.get .rbp)).set .rcx 131072#64
    rip := s.rip + 12#64 }

theorem blob_argument_effect (s : Cpu) (live : s.ms = none) :
    X86.run blobArguments s = readyBlob s := by
  simp only [X86.run, blobArguments, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [lea_q, move_q, move_imm_d]
  simp (config := {decide := true}) [readyBlob, Regs.get_set_ne, BitVec.add_assoc]

def readyCommitment (s : Cpu) : Cpu :=
  { s with regs := (s.regs.set .rsi (s.regs.get .r12)).set .rcx 48#64, rip := s.rip + 8#64 }

theorem commitment_argument_effect (s : Cpu) (live : s.ms = none) :
    X86.run commitmentArguments s = readyCommitment s := by
  simp only [X86.run, commitmentArguments, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [move_q, move_imm_d]
  simp [readyCommitment, BitVec.add_assoc]

end Crypto.Kzg.Challenge.X86_64
