import Proofs.BlsPsi.X86ADXCompleteTail

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2.X86_64 (quiet quiet_public)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state localAccesses)
open Crypto.AES128CTR.X86_64 (observations caller_enter_public caller_return_public)

private theorem project (ops : List Instr) (s : Cpu)
    (access : ∀ i ∈ ops, ∀ z, localAccesses z i = Crypto.AES128CTR.X86_64.ctrAccesses z i) :
    localTrace ops s = observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [localTrace,observations,access i List.mem_cons_self,ih (step i s) (fun j h => access j (List.mem_cons_of_mem _ h))]

set_option maxRecDepth 16000 in
theorem affine_entry_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    affineTrace s = affineTrace t := by
  obtain ⟨pc,sp,point,_,_⟩ := same
  let prefixCode := callerEnter 296#64 7
  have projection (q : Cpu) : localTrace prefixCode q = observations prefixCode q := by
    apply project
    intro i h u
    change i ∈ callerEnter 296#64 7 at h
    simp only [callerEnter,Crypto.HMACSHA256.X86_64.saveSlots,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have atPC (q : Cpu) (live : q.ms = none) : (execute prefixCode q).rip = q.rip+17#64 := by
    rw [show prefixCode = callerEnter 296#64 7 from rfl,caller_enter_execution _ _ _ live]
    exact (entered_caller_state _ _ _).2.1
  have cap (q : Cpu) (live : q.ms = none) : (execute captureTail (execute prefixCode q)).ms = none := by
    rw [← Crypto.Poly1305.X86_64.execute_append]
    exact (capture_effect q live).live
  have mute : quiet captureTail := by
    intro i h q
    simp only [captureTail,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  have prefixPC : (execute prefixCode s).rip = (execute prefixCode t).rip :=
    (atPC s ls).trans ((congrArg (·+17#64) pc).trans (atPC t lt).symm)
  have capturedPublic := quiet_public captureTail (by decide +kernel) mute (cap s ls) (cap t lt) prefixPC
  have head : localTrace capture s = localTrace capture t := by
    change localTrace (prefixCode++captureTail) s = localTrace (prefixCode++captureTail) t
    rw [local_append,local_append,projection,projection,caller_enter_public _ _ pc sp ls lt,
      show localTrace captureTail (execute prefixCode s) = localTrace captureTail (execute prefixCode t) by
        simpa only [local_projection] using capturedPublic]
  have ms := mask_head s ls
  have mt := mask_head t lt
  have argPub : localTrace affineArgs (maskedCPU s) = localTrace affineArgs (maskedCPU t) := by
    have quietArgs : quiet affineArgs := by
      intro i h u
      simp only [affineArgs,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> rfl
    have samePC : (maskedCPU s).rip = (maskedCPU t).rip := by rw [ms.pc,mt.pc,pc]
    simpa only [local_projection] using quiet_public affineArgs (by decide +kernel) quietArgs
      (affine_arguments _ ms.live).1.live (affine_arguments _ mt.live).1.live samePC
  rw [affineTrace,affineTrace,maskedTrace,maskedTrace,headTrace,headTrace,head,pc,sp,point,argPub]

theorem coordinate_run_public {base : Val} {c d : Invocation base} {a b u v : Cpu} {l r : List Event}
    (left : CoordinateRun c a u l) (right : CoordinateRun d b v r)
    (ar : AffineReturned c a) (br : AffineReturned d b) (stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp) :
    l = r := by
  obtain ⟨m,xn,xm,yn,ym,x,xRight,y,lt⟩ := left.middle
  obtain ⟨n,xn',xm',yn',ym',x',yRight,y',rt⟩ := right.middle
  have head := quiet_public [multiplierAddress] (by decide +kernel) (by
    intro i h u
    obtain rfl := List.mem_singleton.mp h
    rfl) ((congrArg Cpu.ms (multipliers_form a ar.live)).trans ar.live)
    ((congrArg Cpu.ms (multipliers_form b br.live)).trans br.live) (ar.pc.trans br.pc.symm)
  rw [lt,rt,show localTrace [multiplierAddress] a = localTrace [multiplierAddress] b by
      simpa only [local_projection] using head,
    coordinates_same left.start right.start stack x x',coordinates_same xRight yRight stack y y']

private theorem normalize_trace_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    normalizeTrace s = normalizeTrace t := by
  have args : quiet normalizeArgs := by
    intro i h q
    simp only [normalizeArgs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl
  have e := quiet_public normalizeArgs (by decide +kernel) args
    ((congrArg Cpu.ms (normal_arguments s ls)).trans ls)
    ((congrArg Cpu.ms (normal_arguments t lt)).trans lt) pc
  rw [normalizeTrace,normalizeTrace,show localTrace normalizeArgs s = localTrace normalizeArgs t by
    simpa only [local_projection] using e,pc,stack]

private theorem epilogue_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : localTrace epilogue s = localTrace epilogue t := by
  have projectE (q : Cpu) : localTrace epilogue q = observations epilogue q := by
    apply project
    intro i h u
    simp only [epilogue,Crypto.HMACSHA256.X86_64.returnCode,Crypto.HMACSHA256.X86_64.returnSlots,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [projectE,projectE]
  exact caller_return_public _ _ pc sp ls lt

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem complete_tail_public {base : Val} {c d : Invocation base} {s t : Cpu}
    (p : ThroughCoordinates c s) (q : ThroughCoordinates d t) (same : SamePublic c.cpu d.cpu) :
    tailTrace s = tailTrace t := by
  have stack := p.ready.stack.trans ((congrArg (·-344#64) same.2.1).trans q.ready.stack.symm)
  have normals := normalize_trace_public p.ready.live q.ready.live (p.ready.pc.trans q.ready.pc.symm) stack
  let a := normalizedCPU s
  let b := normalizedCPU t
  let na := normalized_candidate p.ready
  let nb := normalized_candidate q.ready
  let ea : SelectionEntry c (selectStart s) (finite c.cpu) := (selection_entry na.ready).2
  let eb : SelectionEntry d (selectStart t) (finite d.cpu) := (selection_entry nb.ready).2
  have startA : canonical (selectStart s).rip = true := by
    rw [show (selectStart s).rip = _ from ea.pc]
    exact ((c.rights .wrapper).code 552 (by decide +kernel)).1
  have startB : canonical (selectStart t).rip = true := by
    rw [show (selectStart t).rip = _ from eb.pc]
    exact ((d.rights .wrapper).code 552 (by decide +kernel)).1
  let k := many_selected (selectStart s) (selection_regions ea) _ ea.mask ea.count ea.live startA 36 (by decide)
  let z := many_selected (selectStart t) (selection_regions eb) _ eb.mask eb.count eb.live startB 36 (by decide)
  have args : quiet selectArguments := by
    intro i h w
    simp only [selectArguments,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  have initial := quiet_public selectArguments (by decide +kernel) args ea.live eb.live
    (na.ready.pc.trans nb.ready.pc.symm)
  have choose : selectionSchedule (selectStart s).rip ((selectStart s).regs.get .rsi)
      ((selectStart s).regs.get .rdi) ((selectStart s).regs.get .r8) 36 =
    selectionSchedule (selectStart t).rip ((selectStart t).regs.get .rsi)
      ((selectStart t).regs.get .rdi) ((selectStart t).regs.get .r8) 36 := by
    rw [ea.pc,eb.pc,ea.old,eb.old,ea.new,eb.new,ea.result,eb.result,scratch_shape,scratch_shape]
    change selectionSchedule (base+552#64) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsp-344#64)
      (c.cpu.regs.get .rsi) 36 = _
    rw [same.2.1,same.2.2.1,same.2.2.2.1]
    rfl

  have exitPC : (afterSelect s).rip = (afterSelect t).rip := by
    rw [show (afterSelect s).rip = _ from k.pc,show (afterSelect t).rip = _ from z.pc,ea.pc,eb.pc]
  have exitSP := k.stack.trans (ea.stack.trans ((congrArg (·-344#64) same.2.1).trans (z.stack.trans eb.stack).symm))
  have sa := cleared (afterSelect s) .rax k.live
  have sb := cleared (afterSelect t) .rax z.live
  have clear : localTrace [clearLo .rax] (afterSelect s) = localTrace [clearLo .rax] (afterSelect t) := by
    change [((afterSelect s).rip,clearLo .rax,[])] = [((afterSelect t).rip,clearLo .rax,[])]
    rw [exitPC]
  have final := epilogue_public
    (show (step (clearLo .rax) (afterSelect s)).rip = (step (clearLo .rax) (afterSelect t)).rip by rw [sa,sb,exitPC])
    (show (step (clearLo .rax) (afterSelect s)).regs.get .rsp =
      (step (clearLo .rax) (afterSelect t)).regs.get .rsp by
        rw [sa,sb]; simp (config := {decide := true}) only [Regs.get_set_ne]; exact exitSP)
    ((congrArg Cpu.ms sa).trans k.live) ((congrArg Cpu.ms sb).trans z.live)
  rw [tailTrace,tailTrace,normals,show localTrace selectArguments a = localTrace selectArguments b by
    simpa only [local_projection] using initial,choose,clear,final]

end Crypto.BlsPsi.X86_64.ADX
