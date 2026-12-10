import Proofs.BlsG1Add.X86ADXSelectPath

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7300000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (Event)

structure PublicCopy (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  first : s.regs.get .rbx = t.regs.get .rbx
  second : s.regs.get .rbp = t.regs.get .rbp
  dest : s.regs.get .r12 = t.regs.get .r12
  work : s.regs.get .r13 = t.regs.get .r13
  index : s.regs.get .rdi = t.regs.get .rdi
  count : s.regs.get .r14 = t.regs.get .r14

private theorem test_observations (s : Cpu) (flag dst src : GPR) (live : s.ms = none) :
    wrapperEvents (testAndMove flag dst src) s =
      [(s.rip,⟨.bin .test .q (.reg flag) (.reg flag),3⟩,[]),
       (s.rip+3#64,⟨.cmov .ne .q dst (.reg src),4⟩,[])] := by
  change [(s.rip,_,[]),((step ⟨.bin .test .q (.reg flag) (.reg flag),3⟩ s).rip,_,[])] = _
  rw [step_test_reg_reg .q flag flag live]

private theorem single_index_load (s : Cpu) (d b : GPR) (off : Val) (len : Nat) :
    wrapperEvents [indexedLoad d b off len] s =
      [(s.rip,indexedLoad d b off len,[⟨false,cursorAddress s b off,8⟩])] := by
  simp [wrapperEvents,indexedLoad,indexAddress,cursorAddress,Crypto.P256.ModAdd.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,BitVec.add_assoc,BitVec.add_comm]

private theorem single_index_store (s : Cpu) :
    wrapperEvents [indexStore] s = [(s.rip,indexStore,[⟨true,cursorAddress s .r12 0,8⟩])] := by
  simp [wrapperEvents,indexStore,indexAddress,cursorAddress,Crypto.P256.ModAdd.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Scale.toVal,BitVec.add_assoc,BitVec.add_comm]

private theorem first_load_events (s : Cpu) (live : s.ms = none) :
    wrapperEvents firstLoads s =
      [(s.rip,indexedLoad .rax .r13 576 8,[⟨false,cursorAddress s .r13 576,8⟩]),
       (s.rip+8#64,indexedLoad .rcx .r13 288 8,[⟨false,cursorAddress s .r13 288,8⟩]),
       (s.rip+16#64,indexedLoad .rdx .r13 0 5,[⟨false,cursorAddress s .r13 0,8⟩])] := by
  change wrapperEvents ([indexedLoad .rax .r13 576 8] ++ [indexedLoad .rcx .r13 288 8] ++ [indexedLoad .rdx .r13 0 5]) s = _
  simp only [wrapper_events_append,execute_append,execute_single,single_index_load]
  simp (disch := exact live) only [index_load]
  simp [cursorAddress,Regs.get_set_ne,BitVec.add_assoc]

private theorem overwrite_trace (s : Cpu) (flag source : GPR) (live : s.ms = none) :
    let len := if source = .rbp then 5 else 4
    wrapperEvents (overwrite flag source) s =
      [(s.rip,indexedLoad .rcx source 0 len,[⟨false,cursorAddress s source 0,8⟩]),
       (s.rip+BitVec.ofNat 64 len,⟨.bin .test .q (.reg flag) (.reg flag),3⟩,[]),
       (s.rip+BitVec.ofNat 64 len+3#64,⟨.cmov .ne .q .rax (.reg .rcx),4⟩,[])] := by
  rw [overwrite,wrapper_events_append,single_index_load,execute_single,index_load _ _ _ _ _ live,
    test_observations _ _ _ _ (by exact live)]
  rfl

private theorem stores_public {s t : Cpu} (same : PublicCopy s t) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents storeSequence s = wrapperEvents storeSequence t := by
  simp only [store_sequence_code,wrapper_events_append,execute_append,first_load_events _ ls,first_load_events _ lt]
  simp (disch := first | exact ls | exact lt | decide) only [test_observations,load_candidates,tested_move,overwrite_trace,
    overwrite_effect,Ne.symm,single_index_store]
  simp [cursorAddress,Regs.get_set_ne,same.pc,same.first,same.second,same.dest,same.work,same.index,BitVec.add_assoc]

private theorem cursor_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents cursorCode s = wrapperEvents cursorCode t := by
  have events (q : Cpu) (live : q.ms = none) :
      wrapperEvents cursorCode q = [(q.rip,cursorCode[0]!,[]),(q.rip+4#64,cursorCode[1]!,[]),
        (q.rip+8#64,cursorCode[2]!,[])] := by
    change [(q.rip,_,[]),((step ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩ q).rip,_,[]),
      ((step ⟨.bin .sub .q (.reg .r14) (.imm 1),4⟩ (step ⟨.bin .add .q (.reg .rdi) (.imm 8),4⟩ q)).rip,_,[])] = _
    rw [cursor_add _ live,cursor_sub _ (by exact live),BitVec.add_assoc]
    rfl
  rw [events _ ls,events _ lt,pc]

theorem iteration_public {s t : Cpu} (same : PublicCopy s t) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents checkedLoop s = wrapperEvents checkedLoop t := by
  have a := store_stable s ls
  have b := store_stable t lt
  rw [cursor_code,wrapper_events_append,wrapper_events_append,stores_public same ls lt,
    cursor_public (a.2.1.trans ((congrArg (·+62#64) same.pc).trans b.2.1.symm)) a.1 b.1]

theorem selection_public {a b : Authority} {s t : Cpu} {f g u v f' g' u' v' : Bool}
    (same : PublicCopy s t) (rs : SelectionRights s a) (rt : SelectionRights t b)
    (ls : s.ms = none) (lt : t.ms = none) (loc : canonical s.rip = true)
    (is : s.regs.get .rdi = 0#64) (it : t.regs.get .rdi = 0#64)
    (cs : s.regs.get .r14 = 18#64) (ct : t.regs.get .r14 = 18#64)
    (fs : FlagsFor s f g u v) (ft : FlagsFor t f' g' u' v') (n : Nat) (fits : n ≤ 18) :
    loopTrace s n = loopTrace t n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have l := selection_facts s rs loc ls is cs fs k (by omega)
    have r := selection_facts t rt (same.pc ▸ loc) lt it ct ft k (by omega)
    have aligned : PublicCopy (selectLoop s k) (selectLoop t k) := by
      refine ⟨?_,?_,?_,?_,?_,l.cursor.trans r.cursor.symm,l.counter.trans r.counter.symm⟩
      · rw [l.pc,r.pc,same.pc]
      · exact (l.bases .first).trans (same.first.trans (r.bases .first).symm)
      · exact (l.bases .second).trans (same.second.trans (r.bases .second).symm)
      · exact l.dst.trans (same.dest.trans r.dst.symm)
      · exact (l.bases .infinity).trans (same.work.trans (r.bases .infinity).symm)
    rw [loopTrace,loopTrace,ih (by omega),iteration_public aligned l.live r.live]

end Crypto.BlsG1Add.Standard.X86_64.ADX
