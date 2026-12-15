import Proofs.BlsSkToPk.ARMPrepareReplay

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure Selected (base : Address) (s u : State) : Prop where
  pc : u.pc = destination base (accepted (key s))
  result : u.readReg64 .x0 = status (key s)
  stack : u.sp = (layoutAt s).low
  live : u.status = .Running
  output : u.readReg64 .x20 = s.readReg64 .x1
  memory : Parsed (key s) (layoutAt s) (launch base s).mem u.mem

variable {base : Address} {s t : State}

theorem set_frame (t u : State) (a : Address) (eq : u = t.setPC a) :
    u.pc = a ∧ u.readReg64 .x0 = t.readReg64 .x0 ∧ u.sp = t.sp ∧
    u.status = t.status ∧ u.readReg64 .x20 = t.readReg64 .x20 ∧ u.mem = t.mem := by
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selected_of {u : State} (h : Decided base s t)
    (next : u = t.setPC (destination base (accepted (key s)))) : Selected base s u := by
  obtain ⟨pos,reg,sp,ok,out,mem⟩ := set_frame t u _ next
  exact ⟨pos,reg.trans h.result,sp.trans h.stack,ok.trans h.live,out.trans h.output,by rw [mem]; exact h.memory⟩

theorem selected (r : Resources base s) : Selected base s (decided base s) :=
  selected_of (parse_path r).2 (gate_path r).2

theorem preparation (r : Resources base s) (h : Selected base s t)
    (run : LinkedExecution (imageAt base) s (decisionTrace base s) t) :
    Placement t.sp (base+32128#64) (base+31696#64) ∧
    WordGrants t.mem (base+32128#64) (t.sp+32#64) 12 ∧
    WordGrants t.mem (base+31696#64) (t.sp+128#64) 6 := by
  rw [h.stack]
  have gx : (layoutAt s).area.Disjoint (generatorXY base) :=
    fun p x => r.stackSeparate p x.1 (.inr (.inr (.inr (.inr (.inl x.2)))))
  have oz : (layoutAt s).area.Disjoint (oneLiteral base) :=
    fun p x => r.stackSeparate p x.1 (.inr (.inr (.inr (.inr (.inr (.inl x.2))))))
  have c := r.good.placement (xy := base+32128#64) (one := base+31696#64) r.xyValid r.oneValid gx oz
  have stack (p : Address) (hit : (locals (layoutAt s).low).Contains p) : s.mem.canWrite p 1 = true := by
    rw [← Stack.workspace_eq] at hit
    exact r.stackWrite p (r.good.inside 1952 320 (by change 1952+320 ≤ 2368; decide) p hit)
  refine ⟨c,?_,?_⟩
  · intro i hi
    have bound : 8 * i + 8 ≤ 96 := by omega
    have region := c.part 32 96 (by decide) (by decide)
    exact ⟨keeps_read run _ _ (caller_region_read _ _ r.xyValid r.xyRead _ _ bound),
      keeps_write run _ _ (caller_region_write _ _ region.1 (fun p x => stack p (region.2 p x)) _ _ bound)⟩
  · intro i hi
    have bound : 8 * i + 8 ≤ 48 := by omega
    have region := c.part 128 48 (by decide) (by decide)
    exact ⟨keeps_read run _ _ (caller_region_read _ _ r.oneValid r.oneRead _ _ bound),
      keeps_write run _ _ (caller_region_write _ _ region.1 (fun p x => stack p (region.2 p x)) _ _ bound)⟩

end Crypto.BlsSkToPk.ARM64
