import Proofs.BlsSkToPk.X86MulEntry

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView DataByte)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

variable {a : Authority} {base : Val} {s t : Cpu}

theorem mul_step (h : Staging base s t) (good : (layoutAt s).Good)
    (code : loaded instructions base t) (rights : CodeAuthority instructions base a)
    (target : canonical (mulBase base) = true)
    (w : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p) :
    Both base a t (Child.multiply.events t) (Child.multiply.entered base t) ∧
    AtMul base s (Child.multiply.entered base t) := by
  have pc : t.rip = base + BitVec.ofNat 64 Child.multiply.site := h.pc
  have run := Child.multiply.replay pc h.live target code rights (by rw [h.stack];exact slot_write good w)
  obtain ⟨pos,sp,p,k,q,out,m,l⟩ := Child.multiply.effect base t
  rw [h.stack] at m sp
  exact ⟨Both.main run,pos,sp,out.trans h.output,p.trans h.point,k.trans h.scalar,q.trans h.result,
    ⟨t,h,m⟩,l.trans h.live⟩

theorem mul_launch (r : ParserResources base a s) (live : s.ms = none)
    (h : Selected base s t) (ok : accepted (key s) = true)
    (pools : Pools base s) (code : loaded instructions base t) (rights : CodeAuthority instructions base a)
    (target : canonical (mulBase base) = true)
    (xy : WordGrants a (base+39320#64) (t.regs.get .rsp+32#64) 12)
    (z : WordGrants a (base+38888#64) (t.regs.get .rsp+128#64) 6) :
    Both base a t (mulTrace t) (Child.multiply.entered base (prepared t)) ∧
    AtMul base s (Child.multiply.entered base (prepared t)) := by
  have start : Starts base t := ⟨h.live,by rw [h.pc,destination,ok];rfl,by
    rw [h.stack];exact r.space.placement pools.xyValid pools.oneValid pools.gx pools.oz⟩
  have first := prepare_path start code rights xy z
  have stage := staging (launch_effect base s live) r.space pools h ok
  obtain ⟨q,b⟩ := mul_step stage r.space ((first.standard s).keeps_code
    ⟨rights.code,rights.separate⟩ code) rights target r.stackWrite
  exact ⟨first.append q,b⟩

theorem AtMul.link (h : AtMul base s t) : t.mem.readSize .q (t.regs.get .rsp) = base+311#64 := by
  obtain ⟨_,_,m⟩ := h.before
  rw [m,h.stack,readSize_writeSize_q]
  rfl

theorem AtMul.outside (h : AtMul base s t) (good : (layoutAt s).Good) (live : s.ms = none)
    (p : Val) (away : ¬(layoutAt s).area.Contains p) : t.mem.read p = s.mem.read p := by
  obtain ⟨u,b,m⟩ := h.before
  have eq : t.mem = (Child.multiply.entered base u).mem := by
    obtain ⟨_,_,_,_,_,_,mem,_⟩ := Child.multiply.effect base u
    rw [mem,b.stack,m]
  have first := launch_effect base s live
  rw [eq]
  exact (repeat_link b good p
    (fun x => away (good.inside 1888 320 (by change _ ≤ 2264;decide) p x))
    (fun x => away (good.inside 1880 8 (by change _ ≤ 2264;decide) p x))).trans
    (first.outside good p away)

end Crypto.BlsSkToPk.X86_64
