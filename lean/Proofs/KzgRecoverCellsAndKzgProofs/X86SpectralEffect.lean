import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

def values (b : Step) (s : Cpu) := match b with
  | .forward | .denominator => s.regs.get .r13 + 1048576#64
  | _ => s.regs.get .r13 + 262144#64

def order (c : Context) := c.base + (if c.adx then 12848#64 else 12960#64)

def table (b : Step) (s : Cpu) := match b with
  | .forward | .numerator => s.regs.get .r13 + 524288#64
  | _ => s.regs.get .rbp

def direction (c : Context) (b : Step) :=
  c.base + (if b.inv then -15672#64 else -15680#64)

def Keep (b : Step) (s t : Cpu) :=
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = (match b with | .numerator => table b s | _ => s.regs.get .rbp) ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15 ∧
  t.ms = s.ms

def args (c : Context) (b : Step) (s : Cpu) := execute (code c.adx b) s

def program0 (d p q : Address) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r13 d),7⟩,
   ⟨.lea .q .rsi {ripRel := true,disp := p},7⟩,
   ⟨.lea .q .rdx (fromReg .r13 524288),7⟩,
   ⟨.lea .q .rcx {ripRel := true,disp := q},7⟩]

theorem effect0 (s : Cpu) (live : s.ms = none) (d p q : Address) :
    let t := execute (program0 d p q) s
    Keep .forward s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 28#64 ∧
    t.regs.get .rdi = s.regs.get .r13 + d ∧
    t.regs.get .rsi = s.rip + (14#64 + p) ∧
    t.regs.get .rdx = table .forward s ∧
    t.regs.get .rcx = s.rip + (28#64 + q) := by
  simp only [program0,fromReg,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | rfl) only [step_lea]
  simp (config := {decide := true}) [Keep,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,live,table,BitVec.add_assoc]

def program1 (d p q : Address) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r13 d),7⟩,
   ⟨.lea .q .rsi {ripRel := true,disp := p},7⟩,
   ⟨.lea .q .rdx (fromReg .r13 524288),7⟩,⟨.mov .q (.reg .rbp) (.reg .rdx),3⟩,
   ⟨.lea .q .rcx {ripRel := true,disp := q},7⟩]

theorem effect1 (s : Cpu) (live : s.ms = none) (d p q : Address) :
    let t := execute (program1 d p q) s
    Keep .numerator s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 31#64 ∧
    t.regs.get .rdi = s.regs.get .r13 + d ∧
    t.regs.get .rsi = s.rip + (14#64 + p) ∧
    t.regs.get .rdx = table .numerator s ∧
    t.regs.get .rcx = s.rip + (31#64 + q) := by
  simp only [program1,fromReg,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | rfl) only [step_mov_reg_reg,step_lea]
  simp (config := {decide := true}) [Keep,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,live,table,BitVec.add_assoc]

def program2 (d p q : Address) : List Instr :=
  [⟨.lea .q .rdi (fromReg .r13 d),7⟩,
   ⟨.lea .q .rsi {ripRel := true,disp := p},7⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rbp),3⟩,
   ⟨.lea .q .rcx {ripRel := true,disp := q},7⟩]

theorem effect2 (s : Cpu) (live : s.ms = none) (d p q : Address) :
    let t := execute (program2 d p q) s
    Keep .shift s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 24#64 ∧
    t.regs.get .rdi = s.regs.get .r13 + d ∧
    t.regs.get .rsi = s.rip + (14#64 + p) ∧
    t.regs.get .rdx = table .shift s ∧
    t.regs.get .rcx = s.rip + (24#64 + q) := by
  simp only [program2,fromReg,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | rfl) only [step_mov_reg_reg,step_lea]
  simp (config := {decide := true}) [Keep,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,live,table,BitVec.add_assoc]

#print axioms effect0
#print axioms effect1
#print axioms effect2
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
