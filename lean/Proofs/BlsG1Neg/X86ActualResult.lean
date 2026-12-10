import Proofs.BlsG1Neg.X86ActualPaired

namespace Crypto.BlsG1Neg.X86Profiles
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg platformState)
open Crypto.BlsG1Neg.ARM64 (pointAt coordinate coordinate_valid coordinate_inside words_from_cells)

structure Result {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (out : Cpu) : Prop where
  reference : Crypto.BlsG1Neg.Result (pointAt (byteView c.cpu.mem) (xSource c.cpu))
    (pointAt (byteView out.mem) (xDestination c.cpu))
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (scope accelerated base c.cpu).protected p → ¬(scope accelerated base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 8192 in
theorem Invocation.serialResult {accelerated : Bool} {base : Val} (c : Invocation accelerated base) :
    Result c (complete accelerated c.cpu) := by
  refine ⟨c.serialValue, c.serialReturn.1, c.serialReturn.2.1, c.serialReturn.2.2.1,
    c.serialReturn.2.2.2.1, c.savedRegisters, c.serialPlatform, ?_⟩
  intro p _ outside
  rw [c.serialReturn.2.2.2.2]
  have same := c.childPreserves p (fun h => outside (.inl h)) (fun h => outside (.inr h))
  exact Crypto.ARM64.Imported.read8_of_cell p same

private theorem byte_view_cell (m n : Mem) (p : Val) (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by simp [byteView, Arm64.Memory.ofFn, same]

private theorem point_agrees {accelerated : Bool} {base : Val} {c : Invocation accelerated base} {m n : Mem}
    (held : KeepsBorrowed (scope accelerated base c.cpu) m.read n.read) :
    pointAt (byteView m) (xDestination c.cpu) = pointAt (byteView n) (xDestination c.cpu) := by
  have words (i : Fin 3) := words_from_cells (m := byteView m) (n := byteView n)
    (coordinate_valid c.destinationExtent i)
    (fun p h => byte_view_cell _ _ p
      (held p (.inr (.inl (coordinate_inside c.destinationExtent i h)))).symm)
  unfold pointAt
  rw [words 0, words 1, words 2]

theorem transport_result {accelerated : Bool} {base : Val} {c : Invocation accelerated base} {s : Cpu} {memory : Mem}
    (held : KeepsBorrowed (scope accelerated base c.cpu) s.mem.read memory.read) (serial : Result c s) :
    Result c {s with mem := memory} := by
  refine ⟨?_, serial.status, serial.stack, serial.returns, serial.live, serial.saved, serial.platform, ?_⟩
  · have reference := serial.reference
    rw [point_agrees held] at reference
    exact reference
  · exact fun p owned outside => (held p owned).trans (serial.unchanged p owned outside)

#print axioms transport_result
#print axioms Invocation.serialResult
end Crypto.BlsG1Neg.X86Profiles
