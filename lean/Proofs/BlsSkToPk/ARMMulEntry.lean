import Proofs.BlsSkToPk.ARMStaging

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Mul.ARM64.Standard (EntryMemory EntryCode outerStack entryPoint entryScalar entryOutput)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def mulEntry (base : Address) (s : State) := Child.multiply.entered (prepared (decided base s))

def mulTrace (base : Address) (s : State) :=
  decisionTrace base s ++ prepareTrace base (layoutAt s).low ++
    [⟨base+164#64,mulBase base,(layoutAt s).low,(layoutAt s).low,[]⟩]

structure AtMul (base : Address) (s t : State) : Prop where
  pc : t.pc = mulBase base
  link : t.readReg64 .lr = base+168#64
  stack : t.sp = (layoutAt s).low
  output : t.readReg64 .x20 = s.readReg64 .x1
  point : t.readReg64 .x0 = (layoutAt s).low + 32#64
  scalar : t.readReg64 .x1 = (layoutAt s).low
  result : t.readReg64 .x2 = (layoutAt s).low + 176#64
  memory : Staged (layoutAt s) (key s) (launch base s).mem t.mem
  live : t.status = .Running

variable {base : Address} {s t : State}

theorem mul_step (h : Staging base s t) (code : (wrapper base).CodeLoaded t.mem) :
    LinkedExecution (imageAt base) t [⟨base+164#64,mulBase base,(layoutAt s).low,(layoutAt s).low,[]⟩]
      (Child.multiply.entered t) ∧ AtMul base s (Child.multiply.entered t) := by
  have pc : t.pc = base + BitVec.ofNat 64 Child.multiply.site := h.pc
  have run := Child.multiply.replay pc code h.live
  rw [Child.events_eq _ base _ pc,h.stack] at run
  obtain ⟨pos,link,sp,p,k,q,out,m,l⟩ := Child.multiply.effect base t pc
  exact ⟨run,pos,link,sp.trans h.stack,out.trans h.output,p.trans h.point,k.trans h.scalar,
    q.trans h.result,by rw [m];exact h.memory,l.trans h.live⟩

theorem mul_launch (r : Resources base s) (ok : accepted (key s) = true) :
    LinkedExecution (imageAt base) s (mulTrace base s) (mulEntry base s) ∧ AtMul base s (mulEntry base s) := by
  have first := (gate_path r).1
  obtain ⟨p,h⟩ := staging r first (selected r) ok
  have both := first.append p
  obtain ⟨q,b⟩ := mul_step h (both.keeps_code r.loaded)
  exact ⟨both.append q,b⟩

theorem AtMul.outside (h : AtMul base s t) (r : Resources base s) (p : Address)
    (away : ¬(layoutAt s).area.Contains p) : t.mem.cells p = s.mem.cells p := by
  have first := launch_effect base s r.pc r.aligned r.frameAligned r.writable
  have fit : 1952 + 320 ≤ (layoutAt s).bytes := by change 1952+320 ≤ 2368; decide
  exact (h.memory.frame p (fun x => away (r.good.inside _ _ fit p x))).trans (first.outside r.good p away)

theorem AtMul.aligned (h : AtMul base s t) (r : Resources base s) : t.spAligned = true := by
  apply beq_iff_eq.mpr
  rw [h.stack]
  exact BlsG1Double.ARM64.aligned_sub _ 416#64 (beq_iff_eq.mp r.aligned) (by decide)

theorem Resources.mulAway (r : Resources base s) (p : Address) (hit : (layoutAt s).area.Contains p) :
    ¬staticMember (mulBase base) p := fun x =>
  r.stackSeparate p hit (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))

theorem mul_memory (r : Resources base s) (h : AtMul base s t)
    (path : LinkedExecution (imageAt base) s (mulTrace base s) t) :
    EntryMemory (mulBase base) t := by
  have stack : outerStack t = (layoutAt s).part 0 1952 := by
    rw [outerStack,h.stack]
    exact (layoutAt s).callee_eq.symm
  have point : entryPoint t = (layoutAt s).part 1984 144 := by
    rw [entryPoint,h.point]; exact (layoutAt s).source_eq.symm
  have scalar : entryScalar t = (layoutAt s).part 1952 32 := by
    rw [entryScalar,h.scalar]; exact (layoutAt s).scalar_eq.symm
  have output : entryOutput t = (layoutAt s).part 2128 144 := by
    rw [entryOutput,h.result]; exact (layoutAt s).result_eq.symm
  have read (p : Address) (hit : (layoutAt s).area.Contains p) := keeps_read path _ _ (r.stackRead p hit)
  have write (p : Address) (hit : (layoutAt s).area.Contains p) := keeps_write path _ _ (r.stackWrite p hit)
  have size : (layoutAt s).bytes = 2368 := rfl
  have a : 0+1952 ≤ (layoutAt s).bytes := by rw [size]; decide
  have b : 1984+144 ≤ (layoutAt s).bytes := by rw [size]; decide
  have c : 1952+32 ≤ (layoutAt s).bytes := by rw [size]; decide
  have d : 2128+144 ≤ (layoutAt s).bytes := by rw [size]; decide
  have safe (p : Address) (x : ((layoutAt s).part 2128 144).Contains p) :=
    r.mulAway p (r.good.inside _ _ d p x)
  constructor <;> simp only [stack,point,scalar,output,h.result]
  · exact r.good.extent _ _ a
  · exact fun p x => read p (r.good.inside _ _ a p x)
  · exact fun p x => write p (r.good.inside _ _ a p x)
  · exact r.good.extent _ _ b
  · exact r.good.separate _ _ _ _ (by decide) b
  · exact fun p x => read p (r.good.inside _ _ b p x)
  · exact r.good.extent _ _ c
  · exact r.good.separate _ _ _ _ (by decide) c
  · exact fun p x => read p (r.good.inside _ _ c p x)
  · exact r.good.extent _ _ d
  · exact r.good.separate _ _ _ _ (by decide) d
  · exact fun p x => r.good.separate 1984 144 _ _ (by decide) d p ⟨x.2,x.1⟩
  · exact fun p x => r.good.separate 1952 32 _ _ (by decide) d p ⟨x.2,x.1⟩
  · exact fun p x => write p (r.good.inside _ _ d p x)
  · have bound := r.space
    have al : s.sp.toNat % 16 = 0 := by
      have e : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp r.aligned
      change s.sp.toNat % (2^4) = 0
      rw [← Nat.and_two_pow_sub_one_eq_mod]
      exact congrArg BitVec.toNat e
    change (s.sp - 416#64 + 176#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),BitVec.toNat_sub_of_le (by bv_omega)]
    change (s.sp.toNat - 416 + 176) % 8 = 0
    omega
  · exact fun op p x => safe p x.1 (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,x.2⟩))))))
  · exact fun p x => safe p x.1 (.inr (.inr (.inr (.inr (.inr (.inr x.2))))))
  · exact fun i p x => safe p x.1 (.inr (.inr (.inr (.inl ⟨i,x.2⟩))))

end Crypto.BlsSkToPk.ARM64
