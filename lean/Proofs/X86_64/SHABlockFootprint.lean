import Proofs.X86_64.SHABlockTrace

namespace Crypto.X86_64.SHA

open X86

private def accessShape (i : Instr) : Bool :=
  match i.op with
  | .vload .dqu _ ⟨some .rdx, none, _, disp, false, none, false, _⟩ => disp.toNat ≤ 48
  | .vload .dqa _ ⟨some .rax, none, _, disp, false, none, false, _⟩ => (disp + 128).toNat ≤ 240
  | .vmov .. | .vbin .. | .vshuf .. | .vshufb .. | .valignr .. | .vsha .. => true
  | _ => false

private theorem access_shape : compressionInstructions.all accessShape = true := by decide +kernel

def CompressionFootprint (block keys : Val) (p : Val) : Prop :=
  (∃ j < 64, p = block + BitVec.ofNat 64 j) ∨
  (∃ j < 256, p = keys + BitVec.ofNat 64 j)

private theorem access_inside (s : Cpu) (i : Instr) (keys : Val) (valid : accessShape i = true)
    (pool : s.regs.get .rax = keys + 128) (observed : accessTrace i s = some accesses) :
    ∀ a ∈ accesses, a.write = false ∧
      ∀ p, DataByte a p → CompressionFootprint (s.regs.get .rdx) keys p := by
  rcases i with ⟨op,len⟩
  cases op <;> simp only [accessShape, Bool.false_eq_true] at valid
  all_goals try (solve | simp only [accessTrace, Option.some.injEq] at observed; rw [← observed]; simp)
  case vload kind dst a =>
    rcases a with ⟨r,index,scale,disp,rel,seg,lock,hr⟩
    cases kind <;>
      cases r <;> cases index <;> cases rel <;> cases seg <;> cases lock <;>
      try (cases ‹Seg›)
    all_goals try (solve | simp [accessShape] at valid)
    all_goals rename_i reg
    all_goals cases reg <;> try (solve | simp [accessShape] at valid)
    all_goals
      have used := observed
      simp only [accessTrace, Option.some.injEq] at used
      rw [← used]
      intro access belongs
      obtain rfl := List.mem_singleton.mp belongs
      refine ⟨rfl,fun p hp => ?_⟩
      obtain ⟨j,hj,rfl⟩ := hp
      simp only [Ea.addr, Ea.offset, BitVec.add_zero, Bool.false_eq_true, if_false]
    · have bound : (disp + 128).toNat ≤ 240 := of_decide_eq_true valid
      right
      refine ⟨(disp + 128).toNat + j,by change j < 16 at hj; omega,?_⟩
      rw [pool, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      ac_rfl
    · have bound : disp.toNat ≤ 48 := of_decide_eq_true valid
      left
      refine ⟨disp.toNat + j,by change j < 16 at hj; omega,?_⟩
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      ac_rfl

theorem ObservedSteps.compression_footprint {base code s out events}
    (run : ObservedSteps base code s out events)
    (allowed : code.all (fun i => blockOp i.op) = true) (shape : code.all accessShape = true)
    (aligned : (s.regs.get .rax).toNat % 16 = 0) (pool : s.regs.get .rax = keys + 128) :
    ∀ e ∈ events, ∀ a ∈ e.observation.accesses, a.write = false ∧
      ∀ p, DataByte a p → CompressionFootprint (s.regs.get .rdx) keys p := by
  induction run with
  | done => simp
  | @step i code s mid out a events fetched executed accessed _ ih =>
    have forms := (show blockOp i.op = true ∧ code.all (fun i => blockOp i.op) = true by
      simpa only [List.all_cons, Bool.and_eq_true] using allowed)
    have shapes := (show accessShape i = true ∧ code.all accessShape = true by
      simpa only [List.all_cons, Bool.and_eq_true] using shape)
    have live : s.stopped = false := by
      cases h : s.stopped <;> simp_all [stepLoaded,guard]
    have after : X86.step i s = mid := by simpa [stepLoaded, live, fetched, guard] using executed
    have regs := (block_op_step i.op i.len s live aligned forms.1).2.1
    change (X86.step i s).regs = s.regs at regs
    rw [after] at regs
    intro e member
    rcases List.mem_cons.mp member with rfl | rest
    · exact access_inside s i keys shapes.1 pool accessed
    · have inherited := ih forms.2 shapes.2 (by rw [regs]; exact aligned) (by rw [regs]; exact pool) e rest
      simpa only [regs] using inherited

theorem compression_reads_in_block_or_constants {base s out events}
    (run : ObservedSteps base compressionInstructions s out events)
    (aligned : (s.regs.get .rax).toNat % 16 = 0) (pool : s.regs.get .rax = keys + 128) :
    ∀ e ∈ events, ∀ a ∈ e.observation.accesses, a.write = false ∧
      ∀ p, DataByte a p → CompressionFootprint (s.regs.get .rdx) keys p :=
  run.compression_footprint block_op_allowed access_shape aligned pool

private theorem public_access_eq (i : Instr) (s t : Cpu)
    (valid : accessShape i = true)
    (block : s.regs.get .rdx = t.regs.get .rdx) (keys : s.regs.get .rax = t.regs.get .rax) :
    accessTrace i s = accessTrace i t := by
  rcases i with ⟨op,len⟩
  cases op <;> simp only [accessShape, Bool.false_eq_true] at valid
  all_goals try rfl
  case vload kind dst a =>
    rcases a with ⟨r,index,scale,disp,rel,seg,lock,hr⟩
    cases kind <;> cases r <;> cases index <;> cases rel <;> cases seg <;> cases lock <;> try (cases ‹Seg›)
    all_goals try (solve | simp [accessShape] at valid)
    all_goals rename_i reg
    all_goals cases reg <;> try (solve | simp [accessShape] at valid)
    all_goals simp only [accessTrace, Ea.addr, Ea.offset, Bool.false_eq_true, if_false, block, keys]

theorem ObservedSteps.compression_public_fields {base code s t out other left right}
    (run : ObservedSteps base code s out left) (runOther : ObservedSteps base code t other right)
    (allowed : code.all (fun i => blockOp i.op) = true) (shape : code.all accessShape = true)
    (aligned : (s.regs.get .rax).toNat % 16 = 0)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (block : s.regs.get .rdx = t.regs.get .rdx) (keys : s.regs.get .rax = t.regs.get .rax) :
    left = right := by
  induction run generalizing t other right with
  | done => cases runOther; rfl
  | @step i code s mid out a events fetched executed accessed _ ih =>
    cases runOther with
    | @step _ _ t next _ b ys otherFetch otherRun otherAccess otherTail =>
      have forms : blockOp i.op = true ∧ code.all (fun i => blockOp i.op) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using allowed
      have shapes : accessShape i = true ∧ code.all accessShape = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using shape
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded fetched executed
      obtain ⟨liveOther,ranOther⟩ := ObservedSteps.exec_of_loaded otherFetch otherRun
      have l := block_op_step i.op i.len s live aligned forms.1
      have r := block_op_step i.op i.len t liveOther (by rw [← keys]; exact aligned) forms.1
      have leftRegs : mid.regs = s.regs := ran ▸ l.2.1
      have rightRegs : next.regs = t.regs := ranOther ▸ r.2.1
      have samePC : mid.rip = next.rip := by
        rw [← ran, ← ranOther]
        exact l.2.2.2.trans (by rw [pc]; exact r.2.2.2.symm)
      have sameSP : mid.regs.get .rsp = next.regs.get .rsp := by rw [leftRegs, rightRegs, sp]
      have sameData : a = b := Option.some.inj (accessed.symm.trans
        ((public_access_eq i s t shapes.1 block keys).trans otherAccess))
      exact congrArg₂ List.cons (Event.eq_of_public pc samePC sp sameSP sameData)
        (ih otherTail forms.2 shapes.2 (by rw [leftRegs]; exact aligned) samePC sameSP
          (by rw [leftRegs,rightRegs]; exact block) (by rw [leftRegs,rightRegs]; exact keys))

theorem compression_argument_trace_equal {base s t out other left right}
    (run : ObservedSteps base compressionInstructions s out left)
    (runOther : ObservedSteps base compressionInstructions t other right)
    (aligned : (s.regs.get .rax).toNat % 16 = 0)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (block : s.regs.get .rdx = t.regs.get .rdx) (keys : s.regs.get .rax = t.regs.get .rax) :
    left = right :=
  run.compression_public_fields runOther block_op_allowed access_shape aligned pc sp block keys

end Crypto.X86_64.SHA
