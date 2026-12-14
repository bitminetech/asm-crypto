import Proofs.KzgCellChallenge.X86Reject
import Proofs.KzgCellChallenge.X86LocalRights

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

namespace Crypto.Kzg.CellChallenge.X86_64.Guard
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.Challenge.X86_64 (one_access move_q lea_q)
open Qualified (shortOps checkOps)

def prefixBytes : List (Array UInt8) := [
  #[0x48, 0x8b, 0x07],
  #[0x48, 0x6b, 0xc0, 0x30],
  #[0x48, 0x8b, 0x4f, 0x10],
  #[0x48, 0x69, 0xc9, 0x40, 0x08, 0x00, 0x00],
  #[0x48, 0x01, 0xc8],
  #[0x48, 0x83, 0xc0, 0x70],
  #[0x48, 0x8b, 0x0e],
  #[0x48, 0x39, 0xc1],
  #[0x48, 0x89, 0xf8],
  #[0x48, 0x89, 0xd7],
  #[0x48, 0x8d, 0x56, 0x08],
  #[0x48, 0x89, 0xc6],
  #[0x73, 0x12],
  #[0xb8, 0x01, 0x00, 0x00, 0x00],
  #[0xc3]]

theorem prefix_exact (image : Image) :
    prefixBytes.foldl (· ++ ·) #[] = image.artifact.instructions.extract 0 52 := by
  cases image <;> decide +kernel

def prefixFamily (base : Val) : Family Unit :=
  { family .linuxProbe base with bytes := fun _ => prefixBytes }

theorem fetched_step {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    {authority : Authority} {accesses : List DataAccess}
    (site : Crypto.X86_64.FieldReplay.decodeAt decodeChunk prefixBytes off = some i)
    (pc : s.rip = base + BitVec.ofNat 64 off) (small : off < 2 ^ 64) (code : loaded prefixBytes base s)
    (live : s.ms = none) (known : Form i) (data : observes s i = some accesses)
    (allowed : PermittedAccesses authority s i accesses) :
    LinkedReplay (prefixFamily base) authority s [(s.rip, i, accesses)] (step i s) :=
  .step (r := ()) live (fetch_loaded code pc small site) known data allowed (.nil _)

def checkSequence : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧
      Crypto.X86_64.FieldReplay.decodeAt decodeChunk prefixBytes off = some i) &&
      supported i && (tail.isEmpty || linear i) &&
      checkSequence (off + i.len) tail

theorem replay_sequence {base : Val} {authority : Authority}
    {ops : List Instr} {off : Nat} {s : Cpu}
    (check : checkSequence off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (text : CodeAuthority prefixBytes base authority) (code : loaded prefixBytes base s)
    (ready : Ready authority s ops) :
    ∃ events, LinkedReplay (prefixFamily base) authority s events (X86.run ops s) ∧
      events.length = ops.length ∧ events = eventsFor ops s := by
  induction ops generalizing off s with
  | nil => exact ⟨[], .nil _, rfl, rfl⟩
  | cons i tail ih =>
    simp only [checkSequence, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨⟨small, parsed⟩, legal⟩, linearTail⟩, further⟩ := check
    obtain ⟨live, ⟨a, shown, rights⟩, rest⟩ := ready
    have choices := supported_form legal
    have form : Form i := by
      rcases choices with scalar | ⟨d, r, imm, len, rfl⟩ | rfl | rfl
      · exact .scalar scalar
      · exact .multiply d r imm len
      · exact .reverse
      · exact .payload
    have head := fetched_step parsed pc small code live form shown rights
    cases tail with
    | nil => exact ⟨_, head, rfl, by simp [eventsFor, shown]⟩
    | cons next tail =>
      have allowed : linear i = true := by simpa using linearTail
      have nextPC : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
        rcases choices with scalar | ⟨d, r, imm, len, rfl⟩ | rfl | rfl
        · exact Crypto.X86_64.linear_pc scalar live rest.1 allowed
        · rw [step_imulr _ _ _ _ live (by decide) rfl]
        · exact (word_linear _ live).1
        · exact (word_linear _ live).2
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨events, ran, len, obs⟩ := ih further nextPC (head.keeps_code text code) rest
      refine ⟨_, head.append ran, ?_, ?_⟩
      · simp [len]
      · simp [eventsFor, shown, obs]

theorem text_byte {base : Val} {a : Authority}
    (text : CodeAuthority prefixBytes base a)
    {s : Cpu} {off len : Nat} (pc : s.rip = base + BitVec.ofNat 64 off)
    (range : off + len ≤ byteLength prefixBytes) :
    ∀ p, DataByte ⟨false, s.rip, len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨i, hi, rfl⟩
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact text.code (off + i) (by change i < len at hi; omega)


theorem sites : checkSequence 0 checkOps = true ∧ checkSequence 46 shortOps = true := by
  decide +kernel

def Read (a : Authority) (addr : Val) : Prop :=
  ∀ p, DataByte ⟨false, addr, 8⟩ p → canonical p = true ∧ a.readable p

variable {base : Val} {a : Authority} {s : Cpu}

private theorem no_data (text : CodeAuthority prefixBytes base a)
    {i : Instr} {off : Nat} {tail : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 52)
    (live : s.ms = none) (access : observes s i = some [])
    (later : Ready a (step i s) tail) : Ready a s (i :: tail) :=
  ⟨live, ⟨[], access, text_byte text pc fits, by simp⟩, later⟩

private theorem word_read (text : CodeAuthority prefixBytes base a)
    {i : Instr} {off : Nat} {tail : List Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off + i.len ≤ 52)
    (live : s.ms = none) {addr : Val} (read : Read a addr)
    (access : observes s i = some [⟨false, addr, 8⟩])
    (later : Ready a (step i s) tail) : Ready a s (i :: tail) :=
  ⟨live, ⟨_, access, one_access (text_byte text pc fits) read⟩, later⟩

theorem prefix_ready (text : CodeAuthority prefixBytes base a)
    (pc : s.rip = base) (live : s.ms = none) (m : Read a (s.regs.get .rdi))
    (n : Read a (s.regs.get .rdi + 16#64)) (cap : Read a (s.regs.get .rsi)) :
    Ready a s checkOps := by
  unfold checkOps
  apply word_read text (off := 0)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) m (by simp (config := {decide := true}) [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, loadQ, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get_set_ne])
  rw [load_effect _ _ _ _ _ (by exact live)]
  apply no_data text (off := 3)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [step_imulr .q .rax (.reg .rax) (some 48#64) (by exact live) (by decide) rfl]
  apply word_read text (off := 7)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) n (by simp (config := {decide := true}) [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, loadQ, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get_set_ne])
  rw [load_effect _ .rcx .rdi 16 4 (by exact live)]
  apply no_data text (off := 11)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [step_imulr .q .rcx (.reg .rcx) (some 2112#64) (by exact live) (by decide) rfl]
  apply no_data text (off := 18)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [Crypto.Poly1305.X86_64.step_add_operand _ .rax (.reg .rcx) 3 (by exact live) rfl]
  apply no_data text (off := 21)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [Crypto.Poly1305.X86_64.step_add_operand _ .rax (.imm 112#64) 4 (by exact live) rfl]
  apply word_read text (off := 25)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) cap (by simp (config := {decide := true}) [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, loadQ, Ea.addr, Ea.offset, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get_set_ne])
  rw [load_effect _ .rcx .rsi 0 3 (by exact live)]
  apply no_data text (off := 28)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [Qualified.compare _ (by exact live)]
  apply no_data text (off := 31)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [move_q _ .rax .rdi _ (by exact live)]
  apply no_data text (off := 34)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [move_q _ .rdi .rdx _ (by exact live)]
  apply no_data text (off := 37)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [lea_q _ _ _ _ _ (by exact live)]
  apply no_data text (off := 41)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  rw [move_q _ _ _ _ (by exact live)]
  apply no_data text (off := 44)
    (by simp [Cpu.setFlags, Cpu.setReg, Cpu.setRip, pc, BitVec.add_assoc]) (by decide) (by exact live) rfl
  trivial

theorem tail_ready (text : CodeAuthority prefixBytes base a) (pc : s.rip = base + 46#64)
    (live : s.ms = none) (link : Read a (s.regs.get .rsp)) : Ready a s shortOps := by
  unfold shortOps
  apply no_data text (off := 46) pc (by decide) live rfl
  rw [Crypto.HMACSHA256.X86_64.set_buffer_status _ live]
  refine ⟨live, ⟨_, ?_, one_access (text_byte text (off := 51) ?_ (by decide)) link⟩, trivial⟩
  · simp (config := {decide := true}) [observes, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Regs.get_set_ne]
  · simp [pc, BitVec.add_assoc]

#print axioms prefix_ready
end Crypto.Kzg.CellChallenge.X86_64.Guard
