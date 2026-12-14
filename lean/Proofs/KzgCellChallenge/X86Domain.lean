import Proofs.KzgCellChallenge.X86Prefix
import Proofs.KzgFrFromDigest.X86Entry

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.Kzg.Challenge.X86_64 (load_rip_q move_imm_q move_q lea_q)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)

theorem bswap_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bswap .q .rax, 3⟩ s =
      {s with regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax)), rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word]


def fixedDomain (s : Cpu) : Cpu :=
  let work := s.regs.get .r12
  let low := s.mem.readSize .q (s.rip + 0x2113#64)
  let first := s.mem.writeSize .q (work + 24#64) low
  let high := first.readSize .q (s.rip + 0x211b#64)
  let mem := ((first.writeSize .q (work + 32#64) high).writeSize
    .q (work + 40#64) 0x0010000000000000#64).writeSize .q (work + 48#64) 0x4000000000000000#64
  {s with
    regs := s.regs.set .rax 0x4000000000000000#64
    mem := mem
    rip := s.rip + 54#64}

def domainCounts (s : Cpu) : Cpu :=
  let p := s.regs.get .r12
  let n := Arm64.rev64 (s.regs.get .r14)
  let m := Arm64.rev64 (s.regs.get .r13)
  {s with
    regs := s.regs.set .rax n
    mem := (s.mem.writeSize .q (p + 56#64) m).writeSize .q (p + 64#64) n
    rip := s.rip + 22#64}

set_option maxRecDepth 8192 in
theorem prefix_fixed (s : Cpu) (live : s.ms = none) :
    run (domainCode.take 8) s = fixedDomain s := by
  simp only [domainCode, run, List.take, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [load_rip_q, store_effect, move_imm_q]
  simp (config := {decide := true}) [fixedDomain, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem prefix_counts (s : Cpu) (live : s.ms = none) :
    run (domainCode.drop 8) s = domainCounts s := by
  simp only [domainCode, run, List.drop, List.foldl_cons, List.foldl_nil]
  simp (disch := exact live) only [move_q, bswap_step, store_effect]
  simp (config := {decide := true}) [domainCounts, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc]

theorem domain_effect (s : Cpu) (live : s.ms = none) : run domainCode s = domainCounts (fixedDomain s) := by
  rw [show domainCode = domainCode.take 8 ++ domainCode.drop 8 from rfl]
  change run (domainCode.drop 8) (run (domainCode.take 8) s) = _
  rw [prefix_fixed s live]
  exact prefix_counts (fixedDomain s) live

theorem literal_addresses (s : Cpu) (base : Val) (pc : s.rip = base + 69#64) :
    s.rip + 0x2113#64 = (domainRegion base).base ∧
      s.rip + 0x211b#64 = (domainRegion base).base + 8#64 := by
  rw [pc]
  constructor <;> simp only [domainRegion, BitVec.add_assoc] <;> rfl

theorem seed_effect (s : Cpu) (live : s.ms = none) :
    let out := run seedCode s
    out.rip = s.rip + 8#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs = (s.regs.set .rdi (s.regs.get .r12 + 72#64)).set .r15 0#64 ∧ out.flags.df = s.flags.df := by
  simp only [seedCode, run, List.foldl_cons, List.foldl_nil]
  rw [lea_q _ _ _ _ _ live]
  simp (config := {decide := true}) [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get_set_ne, Value.writeView,
    Value.trunc, Size.bits, Flags.logic, Flags.fromResult, BitVec.add_assoc]

end Crypto.Kzg.CellChallenge.X86_64
