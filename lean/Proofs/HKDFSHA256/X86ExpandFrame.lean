import Proofs.HKDFSHA256.X86Extract
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress HmacRoutine saveCode enteredFrame savedBase
  linked_ready_range_executes localBodies rangeEvents LinkedExecution frame_prologue_ready
  frame_epilogue_ready returnCode)

def ExpandTextRights (base : Val) (authority : Authority) : Prop :=
  ∀ i < expand.image.size,
    canonical (routineAddress base expand + BitVec.ofNat 64 i) = true ∧
      authority.executable (routineAddress base expand + BitVec.ofNat 64 i) ∧
      ¬ authority.writable (routineAddress base expand + BitVec.ofNat 64 i)

theorem expand_prologue_fetched (base : Val) (authority : Authority) (s : Cpu)
    (pc : s.rip = routineAddress base expand) (live : s.ms = none) (direction : s.flags.df = false)
    (loaded : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base authority)
    (writable : ∀ j < 48, canonical (savedBase s + BitVec.ofNat 64 j) = true ∧
      authority.writable (savedBase s + BitVec.ofNat 64 j)) :
    LinkedExecution base authority s (rangeEvents (saveCode .hkdfExpand) s) (enteredFrame .hkdfExpand s) := by
  have positioned := frame_prologue_ready .hkdfExpand base authority s pc live direction
    (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) writable
  have effect : X86.run (saveCode .hkdfExpand) s = enteredFrame .hkdfExpand s := by
    have modeled := Crypto.HMACSHA256.X86_64.enter_frame .hkdfExpand s live
    simpa only [Crypto.HMACSHA256.X86_64.runRange, Crypto.HMACSHA256.X86_64.prologue_decoded,
      Option.map_some, Option.some.injEq] using modeled
  rw [← effect]
  exact linked_ready_range_executes expand base authority 0 s (saveCode .hkdfExpand)
    (by simp [localBodies]) loaded (fun i hi => (text i hi).2.2) positioned

theorem expand_epilogue_fetched (base : Val) (authority : Authority) (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x1d0#64)
    (live : s.ms = none) (direction : s.flags.df = false)
    (loaded : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base authority)
    (readable : ∀ j < 56, canonical (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 j) = true ∧
      authority.readable (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 j)) :
    LinkedExecution base authority s (rangeEvents (returnCode 104#64 4) s) (X86.run (returnCode 104#64 4) s) :=
  linked_ready_range_executes expand base authority 0x1d0 s (returnCode 104#64 4) (by simp [localBodies])
    loaded (fun i hi => (text i hi).2.2)
    (frame_epilogue_ready .hkdfExpand base authority s pc live direction
      (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) readable)

end Crypto.HKDFSHA256.X86_64
