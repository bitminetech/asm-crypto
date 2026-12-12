import Proofs.KzgBitReversal.X86Equal

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem Invocation.codeAt {base : Val} (c : Invocation base) (n : Nat) (inside : n < 152) :
    (codeRegion base).Contains (base + BitVec.ofNat 64 n) :=
  caller_region_contains_offset _ c.codeExtent _ inside

private theorem Invocation.legal {base : Val} (c : Invocation base) : CodeCanonical base :=
  fun n hi => (c.codeAccess _ (c.codeAt n hi)).1

private theorem entered_frame (s : Cpu) :
    (entered s).regs.get .rdi = s.regs.get .rdi ∧ (entered s).regs.get .rsp = s.regs.get .rsp ∧
    (entered s).regs.get .rsi = s.mem.readSize .q (s.regs.get .rsi) ∧
    (entered s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rdx) := by
  simp (config := {decide := true}) [entered, Regs.get_set_ne, Regs.get_set_same]

private theorem entered_stack (s : Cpu) : stackRegion (entered s) = stackRegion s := by
  simp [stackRegion, (entered_frame s).2.1]

theorem domain_call_trace {base : Val} (a b : Invocation base)
    (bits : a.bits = b.bits) (stride : a.stride = b.stride)
    (array : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi) (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (n : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi) (size : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx) :
    observations (callCode a.bits a.stride) a.cpu = observations (callCode b.bits b.stride) b.cpu := by
  rw [ callCode, callCode, ← bits, ← stride,
    observations_append, observations_append, enter_observes a.cpu a.live, enter_observes b.cpu b.live,
    a.pc, b.pc, n, size, enter_effect a.cpu a.live, enter_effect b.cpu b.live]
  obtain ⟨aState, aStack, aN, aSize⟩ := entered_frame a.cpu
  obtain ⟨bState, bStack, bN, bSize⟩ := entered_frame b.cpu
  have equalBody := invocation_trace a.bits a.stride (s := entered a.cpu) (t := entered b.cpu)
    (congrArg (· + 6#64) a.pc) (congrArg (· + 6#64) b.pc) a.live b.live a.legal
    (by rw [aStack]; exact a.returnCanonical) (by rw [bStack]; exact b.returnCanonical)
    a.bitsFit a.strideFit a.multiple (aN.trans a.length) (by rw [bits]; exact bN.trans b.length)
    (aSize.trans a.size) (by rw [stride]; exact bSize.trans b.size)
    (by rw [aState]; exact a.arrayExtent) (by rw [entered_stack]; exact a.stackExtent)
    (by rw [aState, entered_stack]; exact a.arrayStack)
    (by rwa [aState, bState]) (by rwa [aStack, bStack])
  rw [equalBody]

end Crypto.KzgBitReversal.X86_64
