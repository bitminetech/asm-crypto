import Proofs.BlsKeyCacheFill.X86Iteration
namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_append parent_trace_length)
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 19000
set_option maxHeartbeats 2900000

variable {adx : Bool} {base : Val} {s b : Session adx base} {i : Nat} {t x u y : Cpu}

open Crypto.BlsG1Uncompress.X86_64 (CallerABI)
open Crypto.X86_64 (platformState)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)

def Filled (r : Request) (initial m : Arm64.Memory) :=
  ∀ j, r.active j → r.entryAt m j = reference (r.keyAt initial) r.first r.count r.capacity (r.entryAt initial) j

structure Result (s t : Cpu) : Prop where
  abi : CallerABI s t
  platform : platformState t = platformState s
  status : t.regs.get .rax = 0#64
  entries : Filled (request s) (byteView s.mem) (byteView t.mem)
  frame : Preserves (request s) (layoutAt s) (byteView s.mem) (byteView t.mem)

def exitTrace (t : Cpu) := parentTrace checkEnd t ++ parentTrace restore (tested t)

theorem Loop.finish (l : Loop s i t) (done : (request s.cpu).stop ≤ i) :
    s.path t (exitTrace t) (exitState (tested t)) ∧ Result s.cpu (exitState (tested t)) := by
  have a := l.ready
  have r := l.reached
  obtain ⟨h,m,p⟩ := test_effect a.regs s.res.valid a.small r.live l.exit_target
  rw [if_neg (Nat.not_lt.mpr done),a.pc,BitVec.add_assoc] at p
  have live := h.live.trans r.live
  have first : s.path t (parentTrace checkEnd t) (tested t) :=
    embed_main (fragment_replay fragments.2.2.2.1 a.pc r.code s.res.code
      (by rw [bounds_bytes.2.2.2];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) live)
  have before := r.path.choose_spec.append first
  have k : Active s (tested t) := ⟨⟨_,before⟩,h.stack.trans r.stack,live⟩
  have save : Saved s.cpu (tested t) := by unfold Saved;rw [m];exact a.saved
  have z := exit_effect save (stack_good s.cpu s.res.room) k.stack live s.res.returnPC (s.link before)
  have last := embed_main (adx := adx) (exit_path (base := base) p k.code s.res.code live z (s.return_reads k.stack))
  obtain ⟨zero,_,mem,_⟩ := zero_effect _ live
  refine ⟨first.append last,⟨z.stack,z.pc,z.saved,z.live⟩,(before.append last).keeps_platform,
    z.status.trans zero,?_,?_⟩
  · rw [z.memory,mem,m];exact a.cursor.finished done
  · rw [z.memory,mem,m];exact a.frame

theorem exit_public (same : Public s.cpu b.cpu) (l : Loop s i t) (r : Loop b i x)
    : exitTrace t = exitTrace x := by
  have ls := l.reached.live
  have lt := r.reached.live
  have pc := l.ready.pc.trans r.ready.pc.symm
  obtain ⟨a,_,p⟩ := test_effect l.ready.regs s.res.valid l.ready.small ls l.exit_target
  obtain ⟨d,_,q⟩ := test_effect r.ready.regs b.res.valid r.ready.small lt r.exit_target
  have site : (tested t).rip = (tested x).rip := by rw [p,q,pc,same.layout]
  have sp : (tested t).regs.get .rsp = (tested x).regs.get .rsp := by
    rw [a.stack,d.stack,l.reached.stack,r.reached.stack,same.stack]
  have eq (a b : Cpu) (ls : a.ms = none) (lt : b.ms = none) (pc : a.rip = b.rip)
      (sp : a.regs.get .rsp = b.regs.get .rsp) : parentTrace restore a = parentTrace restore b := by
    obtain ⟨_,h,_,k⟩ := zero_effect a ls
    obtain ⟨_,g,_,f⟩ := zero_effect b lt
    have pos : (zeroed a).rip = (zeroed b).rip := by
      simp only [zeroed,success_bytes,clearEax,execute,List.foldl_cons,List.foldl_nil,
        clear_register _ _ ls,clear_register _ _ lt,pc]
    have first : parentTrace success a = parentTrace success b := by
      simp only [success_bytes,parentTrace,pc];rfl
    rw [restore_split,parent_trace_append,parent_trace_append,first]
    exact congrArg _ (restore_public _ _ k f pos (h.trans (sp.trans g.symm)))
  rw [exitTrace,exitTrace,end_public ls lt pc,eq _ _ (a.live.trans ls) (d.live.trans lt) site sp]

theorem exit_count (t : Cpu) : (exitTrace t).length ≤ 11 := by
  rw [exitTrace,List.length_append,parent_trace_length,parent_trace_length];decide +kernel

theorem loop_pair (same : Public s.cpu b.cpu) (fuel : Nat) (l : Loop s i t) (r : Loop b i x)
    (fit : (request s.cpu).stop - i ≤ fuel) :
    ∃ e u v, s.path t e u ∧ b.path x e v ∧ e.length ≤ fuel * roundBound adx + 11 ∧
      Result s.cpu u ∧ Result b.cpu v := by
  induction fuel generalizing i t x with
  | zero =>
    have done : (request s.cpu).stop ≤ i := by omega
    obtain ⟨a,f⟩ := l.finish done
    obtain ⟨d,g⟩ := r.finish (by rw [←same.layout];exact done)
    refine ⟨_,_,_,a,?_,?_,f,g⟩
    · rw [exit_public same l r];exact d
    · rw [Nat.zero_mul];exact exit_count t
  | succ n ih =>
    by_cases test : i < (request s.cpu).stop
    · obtain ⟨e,u,y,p,q,bound,one,two⟩ := round_pair same l r ⟨l.ready.cursor.start,test⟩
      obtain ⟨_,_,_,a,d,k,f,g⟩ := ih one two (by omega)
      refine ⟨_,_,_,p.append a,q.append d,?_,f,g⟩
      rw [List.length_append,Nat.succ_mul];omega
    · obtain ⟨_,_,_,a,d,k,f,g⟩ := ih l r (by omega)
      refine ⟨_,_,_,a,d,?_,f,g⟩
      rw [Nat.succ_mul];omega

def instructionBound (adx : Bool) (s : Cpu) :=
  ((request s).stop - (request s).first) * roundBound adx + 28

theorem paired_serial (same : Public s.cpu b.cpu) :
    ∃ e u v, s.path s.cpu e u ∧ b.path b.cpu e v ∧ e.length ≤ instructionBound adx s.cpu ∧
      Result s.cpu u ∧ Result b.cpu v := by
  obtain ⟨p,l⟩ := Loop.begin s
  obtain ⟨q,r⟩ := Loop.begin b
  have first : (request b.cpu).first = (request s.cpu).first := by rw [same.layout]
  rw [first] at r
  have eq := begin_public s.res.live b.res.live (s.res.pc.trans b.res.pc.symm) same.stack same.layout
    (saved_request _ (stack_good _ s.res.room) s.res.valid s.res.apart)
    (saved_request _ (stack_good _ b.res.room) b.res.valid b.res.apart)
    (by rw [s.res.pc];exact s.target 44 (by decide)) (by rw [s.res.pc];exact s.target 47 (by decide))
  obtain ⟨_,_,_,h,k,n,f,g⟩ := loop_pair same _ l r le_rfl
  rw [←eq] at q
  refine ⟨_,_,_,p.append h,q.append k,?_,f,g⟩
  have := begin_bound s.cpu
  rw [List.length_append,instructionBound]
  omega

end Crypto.BlsKeyCacheFill.X86_64
