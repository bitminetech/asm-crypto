import Proofs.BlsPsi.X86ADXNegDispatch
import Proofs.BlsPsi.X86ADXMulChild

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice)

def multiplyCPU (base : Val) (y : Bool) (s : Cpu) :=
  (mulSite y).enter base (execute (multiplySetup y) s)

def multiplyTrace (y : Bool) (s : Cpu) : List Event :=
  localTrace (multiplySetup y) s ++
    [(s.rip+(if y then 18#64 else 16#64),(mulSite y).call,[⟨true,s.regs.get .rsp-8#64,8⟩])]

def multiplierSlice (base : Val) (y : Bool) : Region :=
  regionSlice (multipliersArea base) (if y then 96 else 0) 96

def multiplyStack (s : Cpu) : Region := regionSlice (frame s) 1200 312

structure MulPlaced {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = Child.mulX.base base
  live : s.ms = none
  loaded : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s
  left : (⟨s.regs.get .rdi,96⟩ : Region) = multiplierSlice base y
  right : (⟨s.regs.get .rsi,96⟩ : Region) = temporary c.cpu
  target : (⟨s.regs.get .rdx,96⟩ : Region) = workCoordinate c.cpu y
  link : (⟨s.regs.get .rsp,8⟩ : Region) = callSlot c.cpu
  stack : (⟨s.regs.get .rsp-312#64,312⟩ : Region) = multiplyStack c.cpu
  returnAddress : s.mem.readSize .q (s.regs.get .rsp) = (mulSite y).resume base

theorem multiply_dispatch {base : Val} {c : Invocation base} {s : Cpu} (y : Bool)
    (pc : s.rip = base+BitVec.ofNat 64 (multiplySite y)) (live : s.ms = none)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64)
    (multiplier : s.regs.get .r12 = (multipliersArea base).base)
    (listed : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s) :
    LinkedReplay (wrapper base) c.authority s (multiplyTrace y s) (multiplyCPU base y s) ∧
      MulPlaced c y (multiplyCPU base y s) := by
  let prepared := execute (multiplySetup y) s
  have shape := multiply_setup y s live
  have nextPC : prepared.rip = s.rip+(if y then 18#64 else 16#64) := congrArg Cpu.rip shape
  have atCall : prepared.rip = base+BitVec.ofNat 64 (mulSite y).site := by
    rw [nextPC,pc]
    cases y <;> rw [BitVec.add_assoc] <;> rfl
  have preparedSP : prepared.regs.get .rsp = s.regs.get .rsp := by
    rw [show prepared = _ from shape]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have slot : prepared.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    rw [preparedSP,sp,callSlot_start]
  have grants (p : Val) (inside : DataByte ⟨true,prepared.regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [preparedSP,sp] at inside
    exact stack_slot_write c p inside
  have setup := multiply_setup_replay y pc live (listed .wrapper) (c.rights .wrapper)
  have call := child_replay (mulSite y) atCall ((congrArg Cpu.ms shape).trans live)
    (setup.keeps_code (c.rights .wrapper) (listed .wrapper)) (c.rights .wrapper) (c.targets (mulSite y)) grants
  rw [nextPC,preparedSP] at call
  have whole : LinkedReplay (wrapper base) c.authority s (multiplyTrace y s) (multiplyCPU base y s) :=
    setup.append call
  refine ⟨whole,⟨?_,(congrArg Cpu.ms shape).trans live,
    fun i => whole.keeps_code (c.rights i) (listed i),?_,?_,?_,?_,?_,?_⟩⟩
  · cases y <;> rfl
  · change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rdi,96⟩ : Region) = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi),show prepared = _ from shape,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rdi),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ .rdi),Regs.get_set_same,multiplier,multiplierSlice]
    cases y <;> rfl
  · change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsi,96⟩ : Region) = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi),show prepared = _ from shape,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rsi),Regs.get_set_same,sp,temporary,scratch_shape]
    rfl
  · change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rdx,96⟩ : Region) = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx),show prepared = _ from shape,
      Regs.get_set_same,sp,workCoordinate,scratch_shape]
    cases y <;> rfl
  · change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp,8⟩ : Region) = _
    rw [Regs.get_set_same,slot]
    rfl
  · change (⟨(prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp-312#64,312⟩ : Region) = _
    rw [Regs.get_set_same,preparedSP,sp]
    change (⟨c.cpu.regs.get .rsp-344#64-8#64-312#64,312⟩ : Region) = ⟨c.cpu.regs.get .rsp-1864#64+1200#64,312⟩
    apply congrArg (fun address => (⟨address,312⟩ : Region))
    bv_omega
  · change (prepared.mem.writeSize .q (prepared.regs.get .rsp-8#64) ((mulSite y).resume base)).readSize .q
      ((prepared.regs.set .rsp (prepared.regs.get .rsp-8#64)).get .rsp) = _
    rw [Regs.get_set_same,read64_write64]

end Crypto.BlsPsi.X86_64.ADX
