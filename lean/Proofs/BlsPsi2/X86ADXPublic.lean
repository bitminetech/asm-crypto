import Proofs.BlsPsi2.X86ADXSerial

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event linear)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter localAccesses operationChecked operation_checked execute_live_before
  caller_enter_execution entered_caller_state)
open Crypto.AES128CTR.X86_64 (observations caller_enter_public caller_return_public)
open Crypto.BlsPsi2.X86Memory (lea_reg)

theorem local_append (a b : List Instr) (s : Cpu) :
    localTrace (a++b) s = localTrace a s ++ localTrace b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append,localTrace,ih]; rfl

private theorem same_projection (ops : List Instr)
    (access : ∀ i ∈ ops, ∀ s, localAccesses s i = Crypto.AES128CTR.X86_64.ctrAccesses s i) (s : Cpu) :
    localTrace ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [localTrace,observations,access i List.mem_cons_self,
      ih (fun j hit => access j (List.mem_cons_of_mem _ hit))]

def quiet (ops : List Instr) : Prop := ∀ i ∈ ops, ∀ s, localAccesses s i = some []

theorem quiet_public (ops : List Instr) {s t : Cpu}
    (forms : ops.all (fun i => operationChecked i.op && linear i) = true)
    (access : quiet ops) (sl : (execute ops s).ms = none) (tl : (execute ops t).ms = none)
    (pc : s.rip = t.rip) : localTrace ops s = localTrace ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons,Bool.and_eq_true] at forms
    have a : (execute tail (step i s)).ms = none := sl
    have b : (execute tail (step i t)).ms = none := tl
    have shape := operation_checked forms.1.1
    have ns := shape.next_pc (execute_live_before _ _ sl) (execute_live_before _ _ a) forms.1.2
    have nt := shape.next_pc (execute_live_before _ _ tl) (execute_live_before _ _ b) forms.1.2
    rw [localTrace,localTrace,access _ List.mem_cons_self,access _ List.mem_cons_self,pc]
    rw [ih forms.2 (fun j h => access j (List.mem_cons_of_mem _ h)) a b (ns.trans ((congrArg (·+BitVec.ofNat 64 i.len) pc).trans nt.symm))]

set_option maxRecDepth 13000 in
set_option maxHeartbeats 3000000 in
private theorem enter_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : localTrace enter s = localTrace enter t := by
  let prefixCode := callerEnter 200#64 7
  have projection (q : Cpu) : localTrace prefixCode q = observations prefixCode q := by
    apply same_projection
    intro i h u
    change i ∈ callerEnter 200#64 7 at h
    simp only [callerEnter,Crypto.HMACSHA256.X86_64.saveSlots,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have cp (q : Cpu) (live : q.ms = none) : (execute prefixCode q).rip = q.rip+17#64 := by
    rw [show prefixCode = callerEnter 200#64 7 from rfl,caller_enter_execution _ _ _ live]
    exact (entered_caller_state _ _ _).2.1
  have locP : (execute prefixCode s).rip = (execute prefixCode t).rip :=
    (cp s ls).trans ((congrArg (·+17#64) pc).trans (cp t lt).symm)
  have cap (q : Cpu) (live : q.ms = none) : (execute captureTail (execute prefixCode q)).ms = none := by
    rw [← Crypto.Poly1305.X86_64.execute_append]
    exact (capture_effect q live).live
  have mute : quiet captureTail := by
    intro i h q
    simp only [captureTail,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  change localTrace (prefixCode++captureTail) s = localTrace (prefixCode++captureTail) t
  rw [local_append,local_append,projection,projection,caller_enter_public _ _ pc sp ls lt,
    quiet_public _ (by decide +kernel) mute (cap s ls) (cap t lt) locP]

theorem affine_trace_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    affineTrace s = affineTrace t := by
  obtain ⟨pc,sp,pt,_⟩ := same
  have h := enter_public pc sp ls lt
  have ms := mask_head s ls
  have mt := mask_head t lt
  have args : localTrace affineArgs (maskedCPU s) = localTrace affineArgs (maskedCPU t) := by
    apply quiet_public affineArgs (by decide +kernel)
    · intro i hit u
      simp only [affineArgs,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · exact (affine_arguments _ ms.live).1.live
    · exact (affine_arguments _ mt.live).1.live
    · rw [ms.pc,mt.pc,pc]
  rw [affineTrace,affineTrace,maskedTrace,maskedTrace,headTrace,headTrace,h,pc,sp,pt,args]

theorem scale_trace_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : scaleTrace s = scaleTrace t := by
  have data : quiet scaleArgs := by
    intro i h u
    simp only [scaleArgs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  rw [scaleTrace,scaleTrace,quiet_public _ (by decide +kernel) data
    (scale_arguments s ls).1.live (scale_arguments t lt).1.live pc,pc,sp]

theorem negate_trace_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : negateTrace s = negateTrace t := by
  have data : quiet negArgs := by
    intro i h u
    simp only [negArgs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> rfl
  rw [negateTrace,negateTrace,quiet_public _ (by decide +kernel) data
    (neg_arguments s ls).1.live (neg_arguments t lt).1.live pc,pc,sp]

theorem selected_trace_public {s t : Cpu} (y : Bool) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (point : s.regs.get .rbx = t.regs.get .rbx) : selectedTrace y s = selectedTrace y t := by
  have data : quiet (selectArgs y) := by
    intro i h u
    simp only [selectArgs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · cases y <;> rfl
    · rfl
    · rfl
  rw [selectedTrace,selectedTrace,quiet_public _ (by cases y <;> decide +kernel) data
    (select_arguments s y ls).1.live (select_arguments t y lt).1.live pc,pc,point]

theorem leave_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : localTrace leave s = localTrace leave t := by
  have project (u : Cpu) : localTrace leave u = observations leave u := by
    apply same_projection
    intro i seen q
    simpa only [leave,Crypto.HMACSHA256.X86_64.returnCode,Crypto.HMACSHA256.X86_64.returnSlots,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] using
      (show i ∈ leave → localAccesses q i = Crypto.AES128CTR.X86_64.ctrAccesses q i from by
        intro h
        simp only [leave,Crypto.HMACSHA256.X86_64.returnCode,Crypto.HMACSHA256.X86_64.returnSlots,
          List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) seen
  rw [project,project]
  exact caller_return_public _ _ pc sp ls lt

end Crypto.BlsPsi2.X86_64.ADX
