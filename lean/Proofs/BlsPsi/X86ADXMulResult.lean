import Proofs.BlsPsi.X86ADXMulAdmission

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event savedReg platformState)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)

structure MultiplyReturned {base : Val} (c : Invocation base) (y : Bool) (s t : Cpu) : Prop where
  pc : t.rip = (mulSite y).resume base
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  live : t.ms = none
  loaded : ∀ i : Image, loaded i.bytes (i.address c.cpu base) t
  value : readCoordinate (byteView t.mem) (workCoordinate c.cpu y).base =
    BlsFp6Mul.product (readCoordinate (byteView s.mem) (multiplierSlice base y).base)
      (readCoordinate (byteView s.mem) (temporary c.cpu).base)
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState t = platformState s
  frame : ∀ p, ¬(workCoordinate c.cpu y).Contains p → ¬(multiplyStack c.cpu).Contains p →
    t.mem.read p = s.mem.read p

set_option maxRecDepth 16000 in
theorem multiply_result {base : Val} {c : Invocation base} {s t : Cpu} {y : Bool} {events : List Event}
    (g : MulPlaced c y s) (values : MultiplyValues c s)
    (path : Mul.Path s (multiply_inputs c g values).authority s events t)
    (result : Mul.NativeResult (multiply_inputs c g values).toResources t) :
    Mul.Path s c.authority s events t ∧ MultiplyReturned c y s t := by
  let inner := multiply_inputs c g values
  have root := BlsFp2MulStandard.X86_64.widen_serial (BlsFp2MulStandard.X86_64.clipped_subset (multiply_resources c g values)) path
  have rsp : s.regs.get .rsp = (callSlot c.cpu).base := congrArg Region.base g.link
  have sp : t.regs.get .rsp = c.cpu.regs.get .rsp-344#64 := by
    have held : t.regs.get .rsp = s.regs.get .rsp+8#64 := result.stack
    rw [held,rsp,callSlot_start,BitVec.sub_add_cancel]
  have preserve (p : Val) (notTarget : ¬(workCoordinate c.cpu y).Contains p)
      (notStack : ¬(multiplyStack c.cpu).Contains p) : t.mem.read p = s.mem.read p := by
    change (byteView t.mem).read8 p = (byteView s.mem).read8 p
    apply read8_of_cell p
    apply BlsFp2MulStandard.X86_64.outer_frame path inner.scopeAuthority p
    intro held
    rcases held with target | stack
    · exact notTarget (g.target ▸ target)
    · exact notStack (g.stack ▸ stack)
  have listed (i : Image) : loaded i.bytes (i.address c.cpu base) t := by
    intro j fits
    let address := i.address c.cpu base + BitVec.ofNat 64 j
    have inCode : codeMember base c.cpu address :=
      ⟨i,caller_region_contains_offset (i.extent c.cpu base) (c.valid i) j fits⟩
    let w := mul_windows c y
    have outsideTarget : ¬(workCoordinate c.cpu y).Contains address := fun h =>
      c.separated address (.inr (w.targetIn address h)) (.inl inCode)
    have outsideStack : ¬(multiplyStack c.cpu).Contains address := fun h =>
      c.separated address (.inr (w.stackIn address h)) (.inl inCode)
    exact (congrArg UInt8.ofBitVec (preserve address outsideTarget outsideStack)).trans (g.loaded i j fits)
  have value := mul_value (a := inner) result
  have dst : s.regs.get .rdx = (workCoordinate c.cpu y).base := congrArg Region.base g.target
  have left : s.regs.get .rdi = (multiplierSlice base y).base := congrArg Region.base g.left
  have right : s.regs.get .rsi = (temporary c.cpu).base := congrArg Region.base g.right
  change readCoordinate (byteView t.mem) (s.regs.get .rdx) =
    BlsFp6Mul.product (readCoordinate (byteView s.mem) (s.regs.get .rdi))
      (readCoordinate (byteView s.mem) (s.regs.get .rsi)) at value
  rw [dst,left,right] at value
  exact ⟨root,⟨result.returns.trans g.returnAddress,sp,result.live,listed,value,result.saved,result.platform,preserve⟩⟩

end Crypto.BlsPsi.X86_64.ADX
