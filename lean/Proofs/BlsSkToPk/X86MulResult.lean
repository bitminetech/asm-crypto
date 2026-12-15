import Proofs.BlsSkToPk.X86Multiply
namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarPublic ScalarResult)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.BlsG1Mul.Standard.X86_64 (SkStatic traceBound scalar_serial_pair Call imageAt literalAt)
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000


open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.ARM64.Imported (read8_of_cell)

structure Multiplied (base : Val) (s x : Cpu) : Prop where
  pc : x.rip = base+311#64
  stack : x.regs.get .rsp = (layoutAt s).low
  live : x.ms = none
  output : x.regs.get .rbp = s.regs.get .rsi
  value : pointValue (byteView x.mem) ((layoutAt s).low+176#64) = coordinates (product (key s))
  frame : ∀ p, ¬(layoutAt s).area.Contains p → x.mem.read p = s.mem.read p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → x.mem.read p = (launch base s).mem.read p

variable {s t x : Cpu} {base : Val} {a : Authority}

theorem multiplied (r : Prefix base a s) (h : AtMul base s t)
    (u : ScalarResult t x (product (key s))) : Multiplied base s x := by
  have g := r.parser.space
  have reg := h.areas.2.2.2.2
  unfold BlsG1Mul.Standard.X86_64.pointOutput at reg
  have frame := u.frame
  rw [reg,h.areas.1] at frame
  have fit : 2216+48 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  refine ⟨u.returned.pc.trans h.link,by rw [u.returned.stack,h.stack];bv_omega,u.returned.live,
    (u.returned.saved 1).trans h.output,by rw [← h.result];exact u.value,?_,?_⟩
  · intro p away
    have same := frame p (fun z => away (g.inside 0 1880 (by change _ ≤ 2264;decide) p z))
      (fun z => away (g.inside 2064 144 (by change _ ≤ 2264;decide) p z))
    exact (show x.mem.read p = t.mem.read p from read8_of_cell p same).trans
      (h.outside g r.live p away)
  · intro p hit
    have same := frame p (fun z => g.separate 0 1880 _ _ (by decide) fit p ⟨z,hit⟩)
      (fun z => g.separate 2064 144 _ _ (by decide) fit p ⟨z,hit⟩)
    refine (show x.mem.read p = t.mem.read p from read8_of_cell p same).trans ?_
    obtain ⟨v,b,m⟩ := h.before
    have eq : t.mem = (Child.multiply.entered base v).mem := by
      obtain ⟨_,_,_,_,_,_,mem,_⟩ := Child.multiply.effect base v
      rw [mem,b.stack,m]
    rw [eq]
    exact repeat_link b g p (fun z => g.separate 1888 320 _ _ (by decide) fit p ⟨z,hit⟩)
      (fun z => g.separate 1880 8 _ _ (by decide) fit p ⟨z,hit⟩)

end Crypto.BlsSkToPk.X86_64
