import Proofs.BlsSkToPk.X86PreparePublic

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def mulEntry (base : Val) (s : Cpu) := Child.multiply.entered base (prepared (decided base s))
def mulTrace (s : Cpu) := prepareTrace s ++ Child.multiply.events (prepared s)

structure AtMul (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = mulBase base
  stack : t.regs.get .rsp = (layoutAt s).low - 8#64
  output : t.regs.get .rbp = s.regs.get .rsi
  point : t.regs.get .rdi = (layoutAt s).low + 32#64
  scalar : t.regs.get .rsi = (layoutAt s).low
  result : t.regs.get .rdx = (layoutAt s).low + 176#64
  before : ∃ source, Staging base s source ∧
    t.mem = source.mem.writeSize .q ((layoutAt s).low-8#64) (Child.multiply.link base)
  live : t.ms = none

variable {a : Authority} {base : Val} {s t : Cpu}

theorem slot_write (good : (layoutAt s).Good)
    (w : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p)
    (p : Val) (hit : DataByte ⟨true,(layoutAt s).low-8#64,8⟩ p) :
    canonical p = true ∧ a.writable p := by
  obtain ⟨j,small,rfl⟩ := hit
  have fit : 1880+8 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  apply w
  apply good.inside _ _ fit
  change (linkSlot s).Contains _
  rw [link_eq]
  have v : (linkSlot s).Valid := good.extent _ _ fit
  rw [link_eq] at v
  exact caller_region_contains_offset _ v j small

theorem repeat_link (h : Staging base s t)
    (good : (layoutAt s).Good) (p : Val) (away : ¬(layoutAt s).workspace.Contains p)
    (notSlot : ¬(linkSlot s).Contains p) :
    (Child.multiply.entered base t).mem.read p = (launch base s).mem.read p := by
  have v : (linkSlot s).Valid := good.extent 1880 8 (by change _ ≤ 2264;decide)
  have d := Crypto.ARM64.Imported.caller_outside_delta _ v p notSlot
  rw [link_eq] at d
  have eq := h.memory.frame p away
  have same := Crypto.ARM64.Imported.read8_of_cell p eq
  obtain ⟨_,_,_,_,_,_,m,_⟩ := Child.multiply.effect base t
  rw [m,h.stack,Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ d]
  exact same

end Crypto.BlsSkToPk.X86_64
