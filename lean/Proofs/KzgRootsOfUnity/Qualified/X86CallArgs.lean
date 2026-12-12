import Proofs.KzgRootsOfUnity.Qualified.X86LoopArgs

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect execute_append)

theorem generator_args {base : Val} {s : Cpu} (pc : s.rip = base + 0x56#64) (live : s.ms = none) :
    execute prepareGenerator s =
      { s with
        regs := (s.regs.set .rdi (base + BitVec.ofInt 64 generatorDelta)).set .rsi (s.regs.get .rbx),
        rip := base + 0x60#64} := by
  simp only [prepareGenerator, execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl, move_effect _ _ _ (by exact live)]
  simp (config := {decide := true}) [Ea.addr, Ea.offset, Value.writeView_q, Regs.get_set_ne, pc, BitVec.add_assoc]
  rfl

theorem power_args (s : Cpu) (live : s.ms = none) :
    execute preparePower s =
      { s with
        regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp)).set .rdx (s.regs.get .rsp + 32#64)
        rip := s.rip + 12#64} := by
  simp only [preparePower, execute, List.foldl_cons, List.foldl_nil, stackAddress]
  rw [step_lea _ .rdi _ live rfl]
  rw [step_lea _ .rsi _ (by exact live) rfl]
  rw [step_lea _ .rdx _ (by exact live) rfl]
  simp (config := {decide := true}) [Ea.addr, Ea.offset, Value.writeView_q, Regs.get_set_ne, BitVec.add_assoc]

def generatorEntry (base : Val) (s : Cpu) : Cpu :=
  { s with
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x65#64)
    regs := ((s.regs.set .rdi (base + BitVec.ofInt 64 generatorDelta)).set .rsi (s.regs.get .rbx)).set .rsp
      (s.regs.get .rsp - 8#64)
    rip := fromU64Base base }

theorem generator_entry_pc (base : Val) (s : Cpu) :
    (generatorEntry base s).rip = fromU64Base base := by
  simp only [generatorEntry]

theorem generator_entry_live (base : Val) (s : Cpu) :
    (generatorEntry base s).ms = s.ms := by
  unfold generatorEntry
  rfl

theorem generator_entry_stack (base : Val) (s : Cpu) :
    (generatorEntry base s).regs.get .rsp = s.regs.get .rsp - 8#64 := by
  simp only [generatorEntry, Regs.get_set_same]

theorem generator_entry_input (base : Val) (s : Cpu) :
    (generatorEntry base s).regs.get .rdi = base + BitVec.ofInt 64 generatorDelta := by
  simp only [generatorEntry, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rdi by decide),
    Regs.get_set_ne _ _ _ _ (show GPR.rsi ≠ .rdi by decide), Regs.get_set_same]

theorem generator_entry_output (base : Val) (s : Cpu) :
    (generatorEntry base s).regs.get .rsi = s.regs.get .rbx := by
  simp only [generatorEntry, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rsi by decide), Regs.get_set_same]

theorem generator_entry_table (base : Val) (s : Cpu) :
    (generatorEntry base s).regs.get .rbx = s.regs.get .rbx := by
  simp only [generatorEntry, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rbx by decide),
    Regs.get_set_ne _ _ _ _ (show GPR.rsi ≠ .rbx by decide), Regs.get_set_ne _ _ _ _ (show GPR.rdi ≠ .rbx by decide)]

theorem generator_entry_order (base : Val) (s : Cpu) :
    (generatorEntry base s).regs.get .rbp = s.regs.get .rbp := by
  simp only [generatorEntry, Regs.get_set_ne _ _ _ _ (show GPR.rsp ≠ .rbp by decide),
    Regs.get_set_ne _ _ _ _ (show GPR.rsi ≠ .rbp by decide), Regs.get_set_ne _ _ _ _ (show GPR.rdi ≠ .rbp by decide)]

theorem generator_entry_return (base : Val) (s : Cpu) :
    (generatorEntry base s).mem.readSize .q ((generatorEntry base s).regs.get .rsp) = base + 0x65#64 := by
  rw [generator_entry_stack]
  simp only [generatorEntry, Crypto.X86_64.read64_write64]

theorem call_generator_effect {base : Val} {s : Cpu} (site : s.rip = base + 0x56#64)
    (live : s.ms = none) (target : canonical (fromU64Base base) = true) :
    execute (prepareGenerator ++ [nearCall x86FromU64Delta x86FromU64Call]) s = generatorEntry base s := by
  rw [execute_append]
  let prepared := execute prepareGenerator s
  have pLive : prepared.ms = none := by
    dsimp only [prepared]
    rw [generator_args site live]
    exact live
  have pRip : prepared.rip = base + 0x60#64 := by
    dsimp only [prepared]
    rw [generator_args site live]
  have pTarget : prepared.rip + 5#64 + BitVec.ofInt 64 (x86FromU64Delta - x86FromU64Call - 5) =
      fromU64Base base := by
    rw [pRip, fromU64Base, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change step (nearCall x86FromU64Delta x86FromU64Call) prepared = _
  rw [call_effect _ _ _ pLive (pTarget.symm ▸ target), pTarget]
  simp (config := {decide := true}) [prepared, generatorEntry, generator_args site live, Regs.get_set_ne,
    site, BitVec.add_assoc]

theorem call_power_effect {base : Val} {s : Cpu} (site : s.rip = base + 0x65#64)
    (live : s.ms = none) (target : canonical (powerBase base) = true) :
    execute (preparePower ++ [nearCall x86PowerDelta x86PowerCall]) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x76#64),
        regs := (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp)).set .rdx (s.regs.get .rsp + 32#64)).set .rsp (s.regs.get .rsp - 8#64),
        rip := powerBase base} := by
  rw [execute_append]
  let prepared := execute preparePower s
  have pLive : prepared.ms = none := by
    dsimp only [prepared]
    rw [power_args _ live]
    exact live
  have pRip : prepared.rip = base + 0x71#64 := by
    dsimp only [prepared]
    rw [power_args _ live]
    change s.rip + 12#64 = _
    rw [site, BitVec.add_assoc]
    rfl
  have pTarget : prepared.rip + 5#64 + BitVec.ofInt 64 (x86PowerDelta - x86PowerCall - 5) =
      powerBase base := by
    rw [pRip, powerBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  change step (nearCall x86PowerDelta x86PowerCall) prepared = _
  rw [call_effect _ _ _ pLive (pTarget.symm ▸ target), pTarget]
  simp (config := {decide := true}) [prepared, power_args _ live, Regs.get_set_ne,
    site, BitVec.add_assoc]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
