import Proofs.Secp256k1PointMul.X86Zero

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument Readable)
open Crypto.Poly1305.X86_64 (DataGrants step_mov)
open Crypto.P256.PointAdd.X86_64 (source destination)
open Crypto.HMACSHA256 (regionSlice_inside disjoint_subsets)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def savedCPU (s : Cpu) := execute saveCode s
def pointedCPU (s : Cpu) := execute enterPointers (savedCPU s)
def copiedCPU (s : Cpu) := execute copyInput (pointedCPU s)

def pointedEvents (s : Cpu) := parentTrace saveCode s ++ parentTrace enterPointers (savedCPU s)
def copiedEvents (s : Cpu) := pointedEvents s ++ parentTrace copyInput (pointedCPU s)

structure Pointers (base : Val) (s t : Cpu) : Prop where
  output : t.regs.get .rbx = s.regs.get .rdx
  scalar : t.regs.get .rbp = s.regs.get .rsi
  point : t.regs.get .rdi = s.regs.get .rdi
  pool : t.regs.get .r15 = (tableAt base).base

private theorem pointer_effect (s : Cpu) (live : s.ms = none) :
    execute enterPointers s = {s with
      regs := ((s.regs.set .rbx (s.regs.get .rdx)).set .rbp (s.regs.get .rsi)).set .r15 (s.rip + 0x10f7#64)
      rip := s.rip + 13#64} := by
  have mov (before : Cpu) (dst src : GPR) (running : before.ms = none) :
      step (moveArgument dst src) before =
        {before with regs := before.regs.set dst (before.regs.get src), rip := before.rip + 3#64} := by
    simp [moveArgument, step_mov, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]
  let first : Cpu := {s with regs := s.regs.set .rbx (s.regs.get .rdx), rip := s.rip + 3#64}
  let second : Cpu := {first with regs := first.regs.set .rbp (first.regs.get .rsi), rip := first.rip + 3#64}
  have lea :
      step ⟨.lea .q .r15 {ripRel := true, disp := 0x10ea#64}, 7⟩ second =
        {second with regs := second.regs.set .r15 (second.rip + 7#64 + 0x10ea#64), rip := second.rip + 7#64} := by
    simp [step, Cpu.stopped, show second.ms = none from live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
      Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]
  simp only [enterPointers, execute, List.foldl_cons, List.foldl_nil, mov _ _ _ live]
  change step _ (step (moveArgument .rbp .rsi) first) = _
  rw [mov first _ _ (show first.ms = none from live)]
  change step _ second = _
  rw [lea]
  simp (config := {decide := true}) [second, first, Regs.get_set_ne, BitVec.add_assoc]

private theorem pointers_granted (s : Cpu) (a : Authority) : DataGrants a enterPointers s :=
  ⟨⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩,
    ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim⟩, trivial⟩

theorem point_pointers {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    EntryFrame base a s (pointedCPU s) (pointedEvents s) ∧
    (pointedCPU s).rip = base + 30#64 ∧ Pointers base s (pointedCPU s) ∧
    (pointedCPU s).mem = (savedCPU s).mem := by
  obtain ⟨start, pc, regs, savedMem⟩ := save_entry c
  let old := savedCPU s
  have effect := pointer_effect old start.live
  have live : (pointedCPU s).ms = none := by
    change (execute enterPointers old).ms = _
    rw [effect]
    exact start.live
  have path := fragment_replay boundary_checked.2.1 pc (start.code c .main) (c.executable .main)
    (pointers_granted old a) live
  have memory : (pointedCPU s).mem = old.mem := by
    change (execute enterPointers old).mem = _
    rw [effect]
  have stack : (pointedCPU s).regs.get .rsp = old.regs.get .rsp := by
    change (execute enterPointers old).regs.get .rsp = _
    rw [effect]
    simp (config := {decide := true}) [Regs.get_set_ne]
  refine ⟨start.extend path live stack (fun p _ => congrArg (fun m : Mem => m.read p) memory), ?_, ?_, memory⟩
  · change (execute enterPointers old).rip = _
    have oldPC : old.rip = _ := pc
    rw [effect]
    change old.rip + 13#64 = _
    rw [oldPC, BitVec.add_assoc]
    rfl
  · have oldRegs : old.regs = _ := regs
    have oldPC : old.rip = _ := pc
    constructor <;> change (execute enterPointers old).regs.get _ = _ <;> rw [effect] <;>
      simp (config := {decide := true}) [oldRegs, oldPC, Regs.get_set_ne, Regs.get_set_same, tableAt, BitVec.add_assoc]

theorem copy_initial {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    EntryFrame base a s (copiedCPU s) (copiedEvents s) ∧
    (copiedCPU s).rip = base + 173#64 ∧ Pointers base s (copiedCPU s) ∧
    LocalCopy s (pointedCPU s) (copiedCPU s) copyInputLayout 12 := by
  obtain ⟨prior, pc, refs, _⟩ := point_pointers c
  let t := pointedCPU s
  have src : source copyInputLayout t = input s := by
    change (⟨t.regs.get .rdi + 0#64, 96⟩ : Region) = ⟨s.regs.get .rdi, 96⟩
    rw [show t.regs.get .rdi = _ from refs.point, BitVec.add_zero]
  have dst : destination copyInputLayout t = Crypto.HMACSHA256.regionSlice (frame s) (568 + 192) 96 :=
    congrArg (fun p => (⟨p, 96⟩ : Region)) (local_base prior.stack 192).symm
  have readable : Readable a (source copyInputLayout t) := by rw [src]; exact c.inputRead
  have separate : (destination copyInputLayout t).Disjoint (source copyInputLayout t) := by
    rw [src, dst]
    exact disjoint_subsets c.frameInput
      (regionSlice_inside _ 760 96 c.stackRead.valid (by change 856 ≤ 912; decide)) (fun _ h => h)
  obtain ⟨after, copied⟩ := EntryFrame.copy_local c prior copyInputLayout 12 192 (by decide) readable dst
    (by decide) separate 30 pc boundary_checked.2.2.1
  have regs := copied.effects.registers
  refine ⟨after, ?_, ⟨(regs _ (by decide)).trans refs.output, (regs _ (by decide)).trans refs.scalar,
    (regs _ (by decide)).trans refs.point, (regs _ (by decide)).trans refs.pool⟩, copied⟩
  have next : (copiedCPU s).rip = (pointedCPU s).rip + 143#64 := copied.effects.pc
  rw [next, pc, BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.PointMul.X86_64
