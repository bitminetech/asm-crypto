import Proofs.BlsG2Uncompress.RISCVFiniteReplay
import Proofs.BlsG2Uncompress.RISCVDispatch

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

def finitePrepared (s : CPU) : CPU := execute clearFlags (runCopy (execute copySetup s) 12)
def finiteParserEntered (base : Addr) (s : CPU) : CPU :=
  entered .parseHigh base (finitePrepared s)

theorem finite_prepared_pc (base : Addr) (s : CPU) (pc : s.pc = base + 0x118#64)
    (access : FiniteCopyAccess s) : (finitePrepared s).pc = base + 0x13e#64 := by
  have endPC := (finite_copy_positions base s pc access.sourceValid access.destValid access.separate).2.1
  have advance := Crypto.AES128CTR.RISCV64.linear_run_pc clearFlags (runCopy (execute copySetup s) 12) (by decide +kernel)
  simp (config := {decide := true}) [finitePrepared, clearFlags, insn,
    Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width,
    Crypto.HMACSHA256.RISCV64.Op.width, endPC, BitVec.add_assoc] at advance ⊢
  exact advance

theorem finite_parser_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x118#64) (pcT : t.pc = base + 0x118#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t) :
    ∃ events, events.length ≤ 400 ∧ Replay base s events (finiteParserEntered base s) ∧
      Replay base t events (finiteParserEntered base t) := by
  have small : PublicFlow [0#5, 2#5, 9#5] s t := ⟨same.pc, by
    intro r member
    apply same.regs r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with h | h | h <;> simp [h]⟩
  obtain ⟨a, aLen, left, right⟩ := finite_prepare_with_access s t pcS pcT imageS imageT entryS entryT small accessS accessT
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  obtain ⟨b, bLen, leftSetup, rightSetup⟩ := invoke_paired .parseHigh (finitePrepared s) (finitePrepared t)
    (finite_prepared_pc base s pcS accessS) (finite_prepared_pc base t pcT accessT) is it es et
  exact ⟨a ++ b, by rw [List.length_append]; omega, left.append leftSetup, right.append rightSetup⟩

attribute [local irreducible] execute runCopy


theorem finite_prepared_stack (s : CPU) (access : FiniteCopyAccess s) :
    (finitePrepared s).reg 2#5 = s.reg 2#5 := by
  have clearStack (u : CPU) : (execute clearFlags u).reg 2#5 = u.reg 2#5 := by
    simp (config := {decide := true}) [clearFlags, execute, insn,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  exact (clearStack _).trans (copied_encoding s access.sourceValid access.destValid access.separate).2

structure Entered (site : CallSite) (base : Addr) (s t : CPU) : Prop where
  first : t.reg 10#5 = site.first s
  second : t.reg 11#5 = site.second s
  third : t.reg 12#5 = site.third s
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  resume : t.reg 1#5 = base + BitVec.ofNat 64 (site.offset + 4)
  pc : t.pc = base + BitVec.ofInt 64 site.delta

theorem entered_effect (site : CallSite) (base : Addr) (s : CPU) :
    Entered site base s (entered site base s) := by
  obtain ⟨a,b,c,d,e,f,g,h,_⟩ := prepare_effect site s
  constructor
  · refine Eq.trans ?_ a
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · refine Eq.trans ?_ b
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · refine Eq.trans ?_ c
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · refine Eq.trans ?_ d
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · refine Eq.trans ?_ e
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · refine Eq.trans ?_ f
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · refine Eq.trans ?_ g
    simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · exact h
  · simp (config := {decide := true}) [entered, CPU.reg, CPU.put]
  · rfl

open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes parser_inputs)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem finite_parser_registers (base : Addr) (s : CPU) (access : FiniteCopyAccess s) :
    (finiteParserEntered base s).reg 10#5 = s.reg 2#5 + 288#64 ∧
    (finiteParserEntered base s).reg 11#5 = s.reg 2#5 + 48#64 ∧
    (finiteParserEntered base s).reg 2#5 = s.reg 2#5 := by
  have e := entered_effect .parseHigh base (finitePrepared s)
  have stack := finite_prepared_stack s access
  exact ⟨e.first.trans (congrArg (· + 288#64) stack), e.second.trans (congrArg (· + 48#64) stack),
    e.stack.trans stack⟩

theorem finite_parser_encoding (base : Addr) (s : CPU) (access : FiniteCopyAccess s) :
    (readWords (finiteParserEntered base s).mem ((finiteParserEntered base s).reg 10#5)).bytes =
      highBytes (readMemoryBytes s.mem (s.reg 9#5)) ∧
    (readWords (finiteParserEntered base s).mem (s.reg 2#5 + 336#64)).bytes =
      lowBytes (readMemoryBytes s.mem (s.reg 9#5)) := by
  have mem : (finiteParserEntered base s).mem = (finitePrepared s).mem :=
    (entered_effect .parseHigh base (finitePrepared s)).memory
  rw [mem, (finite_parser_registers base s access).1]
  have ready : readMemoryBytes (finitePrepared s).mem (s.reg 2#5 + 288#64) =
      masked (readMemoryBytes s.mem (s.reg 9#5)) :=
    prepared_encoding s access.sourceValid access.destValid access.separate
  simpa only [BitVec.add_assoc] using parser_inputs ready

#print axioms finite_prepared_pc
#print axioms finite_parser_paired
#print axioms finite_prepared_stack
#print axioms entered_effect
#print axioms finite_parser_registers
#print axioms finite_parser_encoding

end Crypto.BlsG2Uncompress.RISCV64
