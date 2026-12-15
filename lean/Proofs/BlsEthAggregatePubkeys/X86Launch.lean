import Proofs.BlsEthAggregatePubkeys.X86Prologue


namespace Crypto.BlsEthAggregatePubkeys.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def launch (base : Val) (s : Cpu) := Child.aggregate.entered base (execute capture s)

structure Launched (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = Child.aggregate.receiver base
  stack : t.regs.get .rsp = (layoutAt s).low - 8#64
  input : t.regs.get .rdi = s.regs.get .rdi
  scalar : t.regs.get .rsi = (layoutAt s).low
  output : t.regs.get .rbp = s.regs.get .rsi
  memory : t.mem = (pushedMemory s 6).writeSize .q ((layoutAt s).low - 8#64) (Child.aggregate.link base)
  live : t.ms = none

theorem launch_effect (base : Val) (s : Cpu) (live : s.ms = none) :
    Launched base s (launch base s) := by
  have h := capture_effect s live
  obtain ⟨pos,sp,src,dst,_,out,_,_,m,l⟩ := Child.aggregate.effect base (execute capture s)
  rw [h.stack] at sp m
  rw [h.memory] at m
  exact ⟨pos,sp,src.trans h.input,dst.trans (h.scratch.trans h.stack),out.trans h.outputSaved,m,l.trans h.live⟩

open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {a : Authority} {base : Val} {s t : Cpu}

theorem slot_write (good : (layoutAt s).Good)
    (w : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p)
    (p : Val) (hit : DataByte ⟨true,(layoutAt s).low-8#64,8⟩ p) :
    canonical p = true ∧ a.writable p := by
  obtain ⟨j,small,rfl⟩ := hit
  have fit : 3000+8 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  apply w
  apply good.inside _ _ fit
  change (linkSlot s).Contains _
  rw [link_eq]
  have v : (linkSlot s).Valid := good.extent _ _ fit
  rw [link_eq] at v
  exact caller_region_contains_offset _ v j small

end Crypto.BlsEthAggregatePubkeys.X86_64
