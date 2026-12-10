import Proofs.BlsFpPow.RISCVStandardProduct

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (Replay loaded)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)
open Crypto.BlsFpNeg (Words)

private theorem site_aligned (site : Site) : siteOffset site % 2 = 0 := by
  have all : ∀ site : Site, siteOffset site % 2 = 0 := by decide +kernel
  exact all site

private theorem site_bounds (site : Site) : siteOffset site + 4 ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  have all : ∀ site : Site, siteOffset site + 4 ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by decide +kernel
  exact all site

set_option maxRecDepth 16000 in
private theorem edge_accesses (site : Site) (s : CPU) : (call site).accesses s = [.fetch s.pc 4] := by
  fin_cases site <;> rfl

set_option maxRecDepth 16000 in
theorem call_path {base : Addr} {s : CPU} (c : Invocation base) (site : Site) {d x y : Slot}
    (args : ProductOperands c site s d x y) (canon : @RightCanonical base c s y)
    (pc : s.pc = callAddress base site) (wrapper : Code base s)
    (child : loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s)
    (wrapPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (childPlacement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s.mem) :
    Serial base s [[.fetch s.pc 4]] (entryState base site s) ∧
      ∃ trace answer, Replay Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) (entryState base site s)
        Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode trace (childOutput base site s) ∧
        SerialResult (entryState base site s) (childOutput base site s) answer := by
  have fetch := fetch_permission wrapPlacement pc c.codeAligned (site_aligned site) (site_bounds site)
  have seen := edge_accesses site s
  have permitted : OperandMemory s ((call site).accesses s) := seen.symm ▸ fetch_only fetch
  obtain ⟨bytes⟩ := call_bytes site
  have direct : Serial base s [(call site).accesses s] ((call site).step s) :=
    .step bytes pc wrapper wrapPlacement permitted (.nil _)
  have call : Serial base s [[.fetch s.pc 4]] (entryState base site s) := by
    rw [seen, call_effect site pc] at direct
    exact direct
  have memFields (cpu : CPU) (link target : Addr) : ({ cpu.put 1#5 link with pc := target } : CPU).mem = cpu.mem := rfl
  have memory : (entryState base site s).mem = s.mem := memFields s (returnAddress base site) (calleeBase base)
  have code : loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) (entryState base site s) := by
    intro i fit
    simpa only [memory] using child i fit
  exact ⟨call, child_replay c site args canon code (memory.symm ▸ childPlacement)⟩

end Crypto.BlsFpPow.RISCV64.Standard
