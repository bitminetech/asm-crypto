import Proofs.KzgFrFromU64.X86Entry
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.X86_64.FieldReplay

namespace Crypto.Kzg.FrFromU64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers pushedMemory frame_saved_memory)
open Crypto.X86_64.FieldReplay (loaded fetch fetch_loaded decodeAt)

def inputValue (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rdi)

def stack (s : Cpu) : Val := s.regs.get .rsp
def locals (s : Cpu) : Val := stack s - 88#64
def nestedEntry (s : Cpu) : Val := stack s - 96#64
def multiplyBase (base : Val) : Val := base + BitVec.ofInt 64 x86FrMulDelta
def continueAt (base : Val) : Val := base + 57#64

def framed (s : Cpu) : Cpu :=
  let pushed := saveSlots.foldl saveRegister s
  {pushed with
    regs := pushed.regs.set .rsp (pushed.regs.get .rsp - 40#64)
    flags := Flags.sub .q (pushed.regs.get .rsp) 40#64 pushed.flags
    rip := pushed.rip + 4#64}

def entered (s : Cpu) : Cpu := execute prepareOperands (framed s)

set_option maxRecDepth 12000 in
theorem framed_effect (s : Cpu) (live : s.ms = none) : execute prologue s = framed s := by
  have saves := run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s = _ at saves
  rw [prologue, execute_append, saves]
  let p := saveSlots.foldl saveRegister s
  have active : p.ms = none := live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ p = _
  rw [step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
  simp [Cpu.getReg, Flags.subResult, framed, p, Value.trunc_q]

theorem entry_effect (s : Cpu) (live : s.ms = none) : execute beforeCall s = entered s := by
  rw [beforeCall, execute_append, framed_effect s live]
  rfl

structure EntryReady (s : Cpu) : Prop where
  stack : (entered s).regs.get .rsp = locals s
  source : (entered s).regs.get .rdi = locals s
  destination : (entered s).regs.get .rdx = s.regs.get .rsi
  literal : (entered s).regs.get .rsi = s.rip + BitVec.ofNat 64 x86R2Offset
  memory : (entered s).mem = literalMemory (pushedMemory s 6) (locals s) (inputValue s)
  pc : (entered s).rip = s.rip + 52#64
  live : (entered s).ms = none

theorem framed_stack (s : Cpu) : (framed s).regs.get .rsp = locals s := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same,
    locals, stack, BitVec.sub_sub]
  rfl

theorem framed_reg (s : Cpu) (r : GPR) (apart : r ≠ .rsp) :
    (framed s).regs.get r = s.regs.get r := by
  have keep : ∀ (s : Cpu) (slots : List (GPR × Nat)),
      (slots.foldl saveRegister s).regs.get r = s.regs.get r := by
    intro s slots
    induction slots generalizing s with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih]
      exact Regs.get_set_ne _ _ _ _ apart.symm
  unfold framed
  rw [Regs.get_set_ne _ _ _ _ apart.symm]
  exact keep _ _

theorem framed_pc (s : Cpu) : (framed s).rip = s.rip + 14#64 := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

private theorem framed_memory (s : Cpu) : (framed s).mem = pushedMemory s 6 :=
  frame_saved_memory .key s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem entry_ready (s : Cpu) (live : s.ms = none)
    (preserved : (pushedMemory s 6).readSize .q (s.regs.get .rdi) = inputValue s) : EntryReady s := by
  have status : (framed s).ms = s.ms := rfl
  have ready : LiteralReady (framed s) (entered s) := literal_effect _ (status.trans live)
  refine ⟨ready.stack.trans (framed_stack s), ready.src.trans (framed_stack s),
    ready.dst.trans (framed_reg s .rsi (by decide)), ?_, ?_, ?_, ready.live⟩
  · rw [ready.ptr, framed_pc, BitVec.add_assoc]
    rfl
  · rw [ready.mem, framed_memory, framed_stack, framed_reg s .rdi (by decide), preserved]
  · rw [ready.pc, framed_pc, BitVec.add_assoc]
    rfl

theorem call_decodes :
    decodeAt Crypto.X25519.Add.X86_64.decodeChunk x86Instructions x86CallOffset = some call := by decide +kernel

def called (s : Cpu) : Cpu := step call (entered s)

theorem step_call {base : Val} (s : Cpu) (site : s.rip = base + 52#64) (live : s.ms = none)
    (target : canonical (multiplyBase base) = true) :
    step call s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (continueAt base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := multiplyBase base} := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86FrMulDelta - (x86CallOffset + 5)) = multiplyBase base := by
    rw [site, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have next : s.rip + 5#64 = continueAt base := by
    rw [site, continueAt, BitVec.add_assoc]
    rfl
  unfold call
  rw [step_call_rel _ live (by rw [address]; exact target), address, next]
  rfl

structure CallReady (base : Val) (s : Cpu) : Prop where
  stack : (called s).regs.get .rsp = nestedEntry s
  left : (called s).regs.get .rdi = locals s
  right : (called s).regs.get .rsi = base + BitVec.ofNat 64 x86R2Offset
  destination : (called s).regs.get .rdx = s.regs.get .rsi
  memory : (called s).mem = (literalMemory (pushedMemory s 6) (locals s) (inputValue s)).writeSize .q (nestedEntry s) (continueAt base)
  pc : (called s).rip = multiplyBase base
  live : (called s).ms = none

private theorem allocate_link (s : Cpu) : locals s - 8#64 = nestedEntry s := by
  rw [locals, nestedEntry, BitVec.sub_sub]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem call_ready {base : Val} (s : Cpu) (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (multiplyBase base) = true)
    (preserved : (pushedMemory s 6).readSize .q (s.regs.get .rdi) = inputValue s) : CallReady base s := by
  have ready := entry_ready s live preserved
  have site : (entered s).rip = base + 52#64 := ready.pc.trans (congrArg (· + 52#64) pc)
  have jump : called s = {(entered s) with
      mem := (entered s).mem.writeSize .q ((entered s).regs.get .rsp - 8#64) (continueAt base)
      regs := (entered s).regs.set .rsp ((entered s).regs.get .rsp - 8#64)
      rip := multiplyBase base} := step_call _ site ready.live target
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [jump]
  · rw [Regs.get_set_same, ready.stack, allocate_link]
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans ready.source
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans (ready.literal.trans (congrArg (· + BitVec.ofNat 64 x86R2Offset) pc))
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans ready.destination
  · rw [ready.memory, ready.stack, allocate_link]
  · exact ready.live

end Crypto.Kzg.FrFromU64.X86_64
