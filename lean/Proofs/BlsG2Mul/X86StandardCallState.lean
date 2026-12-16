import Proofs.BlsG2Mul.X86StandardAddResources
import Proofs.BlsG2Mul.X86StandardDoubleResources
import Proofs.BlsG2Mul.X86StandardCallPublic

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg DataByte byteView byteView_write64)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

inductive Child where | double | add | finish deriving DecidableEq

namespace Child
def argumentOffset : Child → Nat | .double => 332 | .add => 725 | .finish => 1065
def resume : Child → Nat | .double => 344 | .add => 745 | .finish => 1085
def entered : Child → Val → Cpu → Cpu | .double => doubleEntry | .add => addEntry | .finish => finalEntry
def events : Child → Cpu → Trace | .double => doubleHead | .add => addHead | .finish => finalHead
def input : Child → Slot | .add => .result | _ => .acc
def dest : Child → Slot | .add => .acc | _ => .result

theorem events_public (k : Child) {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : k.events s = k.events t := by
  cases k
  · exact double_head_public s t ls lt pc sp
  · exact add_head_public s t ls lt pc sp
  · exact final_head_public s t ls lt pc sp

theorem saved (k : Child) (base : Val) (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (k.entered base s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  cases k
  · exact double_entry_saved base s live i
  · exact add_entry_saved base s live i
  · exact final_entry_saved base s live i

theorem written (k : Child) (base : Val) (s : Cpu) (live : s.ms = none) :
    (k.entered base s).mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (base+BitVec.ofNat 64 k.resume) ∧
    (k.entered base s).ms = none := by
  cases k
  · have h := double_args_effect s live
    simp only [entered,doubleEntry,called,h.memory,h.stack,h.live,resume]
    exact ⟨trivial,trivial⟩
  · have h := add_args_effect s live
    simp only [entered,addEntry,called,h.memory,h.stack,h.live,resume]
    exact ⟨trivial,trivial⟩
  · have h := final_args_effect s live
    simp only [entered,finalEntry,called,h.memory,h.stack,h.live,resume]
    exact ⟨trivial,trivial⟩
end Child

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s t : Cpu}

structure Active (c : Invocation base) (s : Cpu) extends Current c s where
  sp : s.regs.get .rsp = work c.cpu
  res : s.regs.get .rbx = output c.cpu
  key : s.regs.get .r13 = scalarPtr c.cpu
  src : s.regs.get .rbp = point c.cpu
  slots : ∀ p, (saved c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p

structure Prepared (c : Invocation base) (k : Child) (s u : Cpu) extends Nested c u where
  pc : u.rip = if k = .double then doubleBase base else addBase base
  ret : u.mem.readSize .q (u.regs.get .rsp) = base + BitVec.ofNat 64 k.resume
  first : u.regs.get .rdi = k.input.addr c.cpu
  second : u.regs.get .rsi = if k = .double then output c.cpu else Slot.selected.addr c.cpu
  result : k ≠ .double → u.regs.get .rdx = k.dest.addr c.cpu
  frame : ∀ p, ¬(childLink c.cpu).Contains p → (byteView u.mem).cells p = (byteView s.mem).cells p

theorem Active.enter (a : Active c s) (k : Child)
    (pc : s.rip = base + BitVec.ofNat 64 k.argumentOffset) :
    Path c.cpu c.authority s (k.events s) (k.entered base s) ∧ Prepared c k s (k.entered base s) := by
  have write (p : Val) (hit : DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    obtain ⟨j,fit,rfl⟩ := hit
    apply c.writeStack _ ∘ c.childStack_inside _ ∘ c.childLink_inside _
    change (childLink c.cpu).Contains (s.regs.get .rsp-8#64+BitVec.ofNat 64 j)
    rw [a.sp,← childLink_base]
    exact caller_region_contains_offset _ c.childLink_valid _ fit
  have frame (p : Val) (away : ¬(childLink c.cpu).Contains p) :
      (byteView (k.entered base s).mem).cells p = (byteView s.mem).cells p := by
    rw [(k.written base s a.live).1,byteView_write64,a.sp,← childLink_base]
    exact word_store_outside _ _ _ c.childLink_valid away
  have active := a.toCurrent.advance (k.written base s a.live).2
    (fun p hp => frame p (fun hit => hp (.inr (c.childStack_inside p (c.childLink_inside p hit)))))
  have target : canonical (base+BitVec.ofNat 64 k.resume) = true := by
    cases k
    · exact c.afterDouble
    · exact c.afterAdd
    · exact c.afterFinal
  have build (sp : (k.entered base s).regs.get .rsp = s.regs.get .rsp - 8#64) :
      Nested c (k.entered base s) ∧
      (k.entered base s).mem.readSize .q ((k.entered base s).regs.get .rsp) = base+BitVec.ofNat 64 k.resume := by
    have link : (k.entered base s).mem.readSize .q ((k.entered base s).regs.get .rsp) =
        base + BitVec.ofNat 64 k.resume := by
      rw [sp,(k.written base s a.live).1,readSize_writeSize_q]
    exact ⟨⟨active,sp.trans (congrArg (· - 8#64) a.sp),by rw [link];exact target⟩,link⟩
  cases k
  · obtain ⟨run,ip,sp,x,y⟩ := double_site s pc a.live c.doubleCanonical a.code ⟨c.access.code,c.wx⟩ write
    exact ⟨Path.wrapper (c := c) run,(build sp).1,ip,(build sp).2,x.trans a.sp,y.trans a.res,
      fun no => False.elim (no rfl),frame⟩
  · obtain ⟨run,ip,sp,x,y,z⟩ := add_site s pc a.live c.addCanonical a.code ⟨c.access.code,c.wx⟩ write
    exact ⟨Path.wrapper (c := c) run,(build sp).1,ip,(build sp).2,x.trans a.res,
      y.trans (congrArg (· + 288#64) a.sp),fun _ => z.trans a.sp,frame⟩
  · obtain ⟨run,ip,sp,x,y,z⟩ := final_site s pc a.live c.addCanonical a.code ⟨c.access.code,c.wx⟩ write
    exact ⟨Path.wrapper (c := c) run,(build sp).1,ip,(build sp).2,x.trans a.sp,
      y.trans (congrArg (· + 288#64) a.sp),fun _ => z.trans a.res,frame⟩

#print axioms Active.enter
end Crypto.BlsG2Mul.Standard.X86_64
