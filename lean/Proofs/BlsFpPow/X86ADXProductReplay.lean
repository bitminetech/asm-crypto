import Proofs.BlsFpPow.X86ADXProduct

namespace Crypto.BlsFpPow.X86_64.Standard.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 300000 in
theorem execute_product_exact {base : Val} (c : Invocation true base) (site : Site) {s : Cpu} (dst lhs rhs : Slot) (differentLeft : dst ≠ lhs) (differentRight : dst ≠ rhs)
    (args : ProductOperands c site s dst lhs rhs) (pc : s.rip = callAddress base site)
    (wrapper : loaded (instructions true) base s) (child : Crypto.BlsFpMul.X86_64.ADX.loaded (calleeBase true base) s) :
    ∃ answer, Native true base c.authority s (productEvents base site s) (productOutput base site s) ∧
      ProductResult base site s (productOutput base site s) answer ∧
      Crypto.BlsFpMul.X86_64.ADX.Inputs (entryState true base site s) (calleeBase true base) := by
  let entry := entryState true base site s
  have entered := call_replay site pc args.active c.calleeTarget wrapper (call_grants c site pc args.stack (call_bound true site))
  have code : Crypto.BlsFpMul.X86_64.ADX.loaded (calleeBase true base) entry := entered.keeps_code c.productRights child
  let inv := child_invocation c site s dst lhs rhs differentLeft differentRight args code
  have invCpu : inv.cpu = entry := rfl
  have invAuthority : inv.authority = childAuthority (calleeBase true base) entry c.authority :=
    rfl
  have result := Crypto.BlsFpMul.X86_64.ADX.native_result inv.cpu (calleeBase true base) inv.inputs inv.stackExtent inv.resultExtent
    inv.stackResult inv.returnCanonical
  have entryPC : inv.cpu.rip = calleeBase true base + BitVec.ofNat 64 0 := by simpa using inv.pc
  obtain ⟨bodyEvents, path⟩ := Crypto.BlsFpMul.X86_64.ADX.fragment_replay Crypto.BlsFpMul.X86_64.ADX.image_checked entryPC inv.code
    inv.codeRights (Crypto.BlsFpMul.X86_64.ADX.call_grants inv.inputs inv.dataRights) result.live
  have scratch := inv.scratch.extent
  have destination := inv.resultExtent
  have lhsWords := inv.leftWord
  have rhsWords := inv.rightWord
  have inputs := inv.inputs
  rw [invAuthority, invCpu] at path
  rw [invCpu] at result scratch destination lhsWords rhsWords inputs
  have observed := path.observes
  rw [observed] at path
  have native : Native true base c.authority entry
      (Crypto.BlsFpMul.X86_64.ADX.observe Crypto.BlsFpMul.X86_64.ADX.stagedCode entry) (productOutput base site s) := by
    simpa only [List.append_nil] using Native.accelerated (product_weaken path) (.done _ _ _ _)
  have returned := result.returns.trans (nested_return true base site s)
  have stack := result.stack.trans (congrArg (· + 8#64) (call_restores_address true site base s).2)
  have original : innerStack s + 8#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  exact ⟨_, .wrapper entered native, ⟨result, lhsWords, rhsWords, returned, stack.trans original,
    child_frame site scratch destination result⟩, inputs⟩


end Crypto.BlsFpPow.X86_64.Standard.ADX
