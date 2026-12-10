import Proofs.BlsFpSignBit.X86StandardCode
import Proofs.BlsFpCanonical.X86StandardPrepared
import Proofs.Poly1305.X86MacFragments
import Proofs.X86_64.FieldReplay

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86
open Crypto.BlsFpSignBit.Standard
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory lea_stack)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.BlsFpCanonical.X86_64.StandardCall (framed framed_effect framed_memory framed_reg framed_stack framed_pc stack locals nestedEntry)

def prepare : List Instr := [move .rbx .rsi, ⟨.lea .q .rsi {base := some .rsp, disp := 0#64}, 4⟩]
def entered (s : Cpu) : Cpu := execute prepare (framed s)
def called (s : Cpu) : Cpu := step call (entered s)
def canonicalBase (base : Val) : Val := base + BitVec.ofInt 64 x86CanonicalDelta
def continueAt (base : Val) : Val := base + 26#64

theorem entry_effect (s : Cpu) (live : s.ms = none) : execute beforeCall s = entered s := by
  change execute (Crypto.BlsFpCanonical.X86_64.StandardCall.prologue ++ prepare) s = entered s
  rw [execute_append, framed_effect _ live]
  rfl

structure EntryFacts (s : Cpu) : Prop where
  stack : (entered s).regs.get .rsp = locals s
  source : (entered s).regs.get .rdi = s.regs.get .rdi
  destination : (entered s).regs.get .rsi = locals s
  savedOutput : (entered s).regs.get .rbx = s.regs.get .rsi
  memory : (entered s).mem = pushedMemory s 6
  pc : (entered s).rip = s.rip + 21#64
  live : (entered s).ms = none

attribute [local irreducible] framed

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem entry_facts (s : Cpu) (live : s.ms = none) : EntryFacts s := by
  have active : (framed s).ms = none := by unfold framed; exact live
  have shape : (entered s) =
      {(framed s) with
        regs := ((framed s).regs.set .rbx ((framed s).regs.get .rsi)).set .rsi ((framed s).regs.get .rsp)
        rip := (framed s).rip + 7#64} := by
    simp (config := {decide := true}) [entered, prepare, execute, move_effect, lea_stack, active,
      Regs.get_set_ne, BitVec.add_assoc]
  constructor <;> rw [shape]
  · simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp), framed_stack]
  · simp only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi)]
    exact framed_reg s .rdi (by decide)
  · change (((framed s).regs.set .rbx ((framed s).regs.get .rsi)).set .rsi
        ((framed s).regs.get .rsp)).get .rsi = locals s
    rw [Regs.get_set_same, framed_stack]
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rbx), Regs.get_set_same, framed_reg _ _ (by decide)]
  · exact framed_memory s
  · rw [framed_pc, BitVec.add_assoc]
    rfl
  · exact active

theorem call_decodes : decodeAt decodeChunk x86Instructions x86CallOffset = some call := by
  decide +kernel

theorem step_call {base : Val} (s : Cpu) (site : s.rip = base + 21#64) (live : s.ms = none)
    (target : canonical (canonicalBase base) = true) :
    step call s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (continueAt base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := canonicalBase base} := by
  have dst : s.rip + 5#64 + BitVec.ofInt 64 (x86CanonicalDelta - (x86CallOffset + 5)) = canonicalBase base := by
    rw [site, canonicalBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have next : s.rip + 5#64 = continueAt base := by
    rw [site, continueAt, BitVec.add_assoc]
    rfl
  unfold call
  rw [step_call_rel _ live (by rw [dst]; exact target), dst, next]
  rfl

structure CallFacts (base : Val) (s : Cpu) : Prop where
  stack : (called s).regs.get .rsp = nestedEntry s
  source : (called s).regs.get .rdi = s.regs.get .rdi
  destination : (called s).regs.get .rsi = locals s
  savedOutput : (called s).regs.get .rbx = s.regs.get .rsi
  memory : (called s).mem = (pushedMemory s 6).writeSize .q (nestedEntry s) (continueAt base)
  pc : (called s).rip = canonicalBase base
  live : (called s).ms = none

attribute [local irreducible] entered called

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem call_facts {base : Val} (s : Cpu) (pc : s.rip = base) (live : s.ms = none)
    (target : canonical (canonicalBase base) = true) : CallFacts base s := by
  have entry := entry_facts s live
  have site := entry.pc.trans (congrArg (· + 21#64) pc)
  have jump : called s = {(entered s) with
      mem := (entered s).mem.writeSize .q ((entered s).regs.get .rsp - 8#64) (continueAt base)
      regs := (entered s).regs.set .rsp ((entered s).regs.get .rsp - 8#64)
      rip := canonicalBase base} := by rw [called]; exact step_call _ site entry.live target
  have stackSlot : locals s - 8#64 = nestedEntry s := by rw [locals, nestedEntry, BitVec.sub_sub]; rfl
  constructor <;> rw [jump]
  · rw [Regs.get_set_same, entry.stack, stackSlot]
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans entry.source
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans entry.destination
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans entry.savedOutput
  · rw [entry.memory, entry.stack, stackSlot]
  · exact entry.live

end Crypto.BlsFpSignBit.X86_64.StandardCall
