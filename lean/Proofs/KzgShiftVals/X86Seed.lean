import Proofs.KzgShiftVals.X86Enter
import Proofs.KzgFrInverse.X86OneGrants
import Proofs.KzgFrInverse.X86MemoryBridge
import Proofs.KzgFrInverse.X86OnePublic

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copy_one_grants insertedLiteral inserted_live inserted_pc inserted_regs
  copies_one_effect initialized_words copy32_value)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords)

def locateOne : List Instr :=
  [⟨.lea .q .rcx {ripRel := true, disp := BitVec.ofNat 64 (x86OneOffset - 0x17 - 7)}, 7⟩,
   ⟨.lea .q .rdx {base := some .rsp}, 4⟩]

def zeroIndex : Instr := ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩

private theorem seed_split : seedPower = (locateOne ++ copyOne) ++ [zeroIndex] := rfl

def located (s : Cpu) := execute locateOne s

theorem locate_effect {base : Val} {s : Cpu} (site : s.rip = base + 23#64) (live : s.ms = none) :
    located s =
      { s with regs := (s.regs.set .rcx (literalArea base).base).set .rdx (s.regs.get .rsp)
               rip := s.rip + 11#64 } := by
  simp only [located, locateOne, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl]
  rw [step_lea _ .rdx _ (by exact live) rfl]
  have delta : s.rip + 7#64 + BitVec.ofNat 64 (x86OneOffset - 0x17 - 7) = (literalArea base).base := by
    rw [site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp (config := {decide := true}) [Ea.addr, Ea.offset, Value.writeView_q, delta, BitVec.add_assoc]

theorem zero_effect (s : Cpu) (live : s.ms = none) :
    (step zeroIndex s).regs = s.regs.set .r13 0#64 ∧
      (step zeroIndex s).rip = s.rip + 3#64 ∧ (step zeroIndex s).mem = s.mem ∧ (step zeroIndex s).ms = none := by
  simp (config := {decide := true}) [zeroIndex, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Flags.logic]

def seeded (s : Cpu) := execute seedPower s

theorem seed_effect (s : Cpu) (live : (located s).ms = none) :
    seeded s = step zeroIndex (insertedLiteral (located s)) := by
  rw [seeded, seed_split, execute_append, execute_append]
  change step zeroIndex (execute copyOne (located s)) = _
  rw [copies_one_effect]
  exact live

structure Seeded (s t : Cpu) (source : Val) : Prop where
  rip : t.rip = s.rip + 44#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  values : t.regs.get .rbx = s.regs.get .rbx
  count : t.regs.get .rbp = s.regs.get .rbp
  factor : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = 0#64
  live : t.ms = none
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rsp)
    (fun i => (byteView s.mem).read64 (source + BitVec.ofNat 64 (8 * i))) 4

theorem seed_fields {base : Val} {s : Cpu} (site : s.rip = base + 23#64) (live : s.ms = none)
    (sourceValid : (literalArea base).Valid) (targetValid : (⟨s.regs.get .rsp, 32⟩ : Region).Valid)
    (separate : (literalArea base).Disjoint ⟨s.regs.get .rsp, 32⟩) :
    Seeded s (seeded s) (literalArea base).base := by
  let a := located s
  let b := insertedLiteral a
  have aFields := locate_effect site live
  have source : a.regs.get .rcx = (literalArea base).base := by rw [show a = _ from aFields]; simp
  have target : a.regs.get .rdx = s.regs.get .rsp := by rw [show a = _ from aFields]; simp
  have aLive : a.ms = none := by rw [show a = _ from aFields]; exact live
  have bLive : b.ms = none := (inserted_live a).trans aLive
  have value := initialized_words a (source.symm ▸ sourceValid) (target.symm ▸ targetValid)
    (by rw [source, target]; exact separate)
  have mem : a.mem = s.mem := by rw [show a = _ from aFields]
  rw [source, target, mem] at value
  have indexed := zero_effect b bLive
  rw [seed_effect s aLive]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, indexed.2.2.2, ?_⟩
  · rw [indexed.2.1, show b.rip = a.rip + 30#64 from inserted_pc a, show a.rip = s.rip + 11#64 from congrArg Cpu.rip aFields,
      BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [indexed.1, Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .rsp),
      show b.regs.get .rsp = a.regs.get .rsp from inserted_regs a .rsp (by decide),
      show a = _ from aFields]
    simp
  · rw [indexed.1, Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .rbx),
      show b.regs.get .rbx = a.regs.get .rbx from inserted_regs a .rbx (by decide),
      show a = _ from aFields]
    simp
  · rw [indexed.1, Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .rbp),
      show b.regs.get .rbp = a.regs.get .rbp from inserted_regs a .rbp (by decide),
      show a = _ from aFields]
    simp
  · rw [indexed.1, Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .r12),
      show b.regs.get .r12 = a.regs.get .r12 from inserted_regs a .r12 (by decide),
      show a = _ from aFields]
    simp
  · rw [indexed.1, Regs.get_set_same]
  · rw [indexed.2.2.1]
    exact value

end Crypto.Kzg.ShiftVals.X86_64
