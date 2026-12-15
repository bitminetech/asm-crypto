import Proofs.BlsKeyCacheFill.ARMIteration

namespace Crypto.BlsKeyCacheFill.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append savedRegister)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read)
set_option maxRecDepth 23000
set_option maxHeartbeats 5200000

def Filled (r : Request) (initial m : Arm64.Memory) :=
  ∀ j, r.active j → r.entryAt m j = reference (r.keyAt initial) r.first r.count r.capacity (r.entryAt initial) j

structure Result (s out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  entries : Filled (request s) s.mem out.mem
  frame : Preserves (request s) (layoutAt s) s.mem out.mem
  pc : out.pc = s.readReg64 .lr
  stackRestored : out.sp = s.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def exitTrace (pc sp lr : Word) :=
  two (pc+72#64) (sp-240#64) (pc+328#64) ++ (straight (pc+328#64) (sp-240#64) [[]] ++
    returnEvents (pc+328#64+4#64) (sp-240#64) lr)

variable {s b t x : State} {i : Nat}

theorem Loop.finish (l : Loop s i t) (r : Resources s) (done : (request s).stop ≤ i) :
    LinkedExecution (imageAt s.pc) t (exitTrace s.pc s.sp (s.readReg64 .lr)) (exitState (tested t)) ∧
      Result s (exitState (tested t)) := by
  have a := l.ready
  obtain ⟨h,m,p⟩ := test_effect a.regs r.valid a.small
  rw [if_neg (Nat.not_lt.mpr done),a.pc,BitVec.add_assoc] at p
  have live := h.live.trans (a.live.trans r.live)
  have first : LinkedExecution (imageAt s.pc) t (decodedEvents checkEnd t) (tested t) :=
    segment fragments.2.2.2.1 a.pc (l.reached.code r) live
  have save : Saved s (tested t) := by unfold Saved;rw [m];exact a.saved
  have start : (tested t).pc = s.pc+328#64 := p
  have sp := h.stack.trans a.stack
  have z := exit_effect save r.good sp r.aligned live
    (fun j => keeps_read (l.reached.next first).path.choose_spec _ _ (r.saved_read j))
  have last := exit_path start (first.keeps_code (l.reached.code r)) z
  have clear (v : State) : decodedEvents success v = straight v.pc v.sp [[]] := by rw [success_bytes];rfl
  have events := z.events
  have zp : (zeroed (tested t)).pc = (tested t).pc+4#64 := by rw [zero_effect];rfl
  have zs : (zeroed (tested t)).sp = (tested t).sp := by rw [zero_effect];rfl
  have both := first.append last
  rw [end_events,restore_split,decodedEvents_append,clear,
    show runDecoded success (tested t) = zeroed (tested t) from rfl,events,zp,zs,start,sp,a.pc,a.stack] at both
  refine ⟨both,?_⟩
  rw [exit_eq]
  refine ⟨z.value.trans (zero_status _),?_,?_,z.pc,z.stack,z.live,z.saved⟩
  · rw [z.memory,zero_effect]
    change Filled (request s) s.mem (tested t).mem
    rw [m]
    exact a.cursor.finished done
  · rw [z.memory,zero_effect]
    change Preserves _ _ _ (tested t).mem
    rw [m]
    exact a.frame

theorem loop_pair (same : Public s b) (ls : Resources s) (lb : Resources b)
    (fuel : Nat) (l : Loop s i t) (r : Loop b i x) (fit : (request s).stop - i ≤ fuel) :
    ∃ u v e, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e v ∧
      e.length ≤ fuel * roundBound + 11 ∧ Result s u ∧ Result b v := by
  induction fuel generalizing i t x with
  | zero =>
    have done : (request s).stop ≤ i := by omega
    obtain ⟨a,f⟩ := l.finish ls done
    obtain ⟨d,g⟩ := r.finish lb (by rw [←same.layout];exact done)
    refine ⟨_,_,_,a,?_,?_,f,g⟩
    · rw [same.pc,same.stack,same.link];exact d
    · rw [Nat.zero_mul];exact le_rfl
  | succ n ih =>
    by_cases test : i < (request s).stop
    · obtain ⟨e,u,y,p,q,bound,one,two⟩ := round_pair same ls lb l r ⟨l.ready.cursor.start,test⟩
      obtain ⟨_,_,_,a,d,k,f,g⟩ := ih one two (by omega)
      refine ⟨_,_,_,p.append a,q.append d,?_,f,g⟩
      rw [List.length_append,Nat.succ_mul]
      omega
    · obtain ⟨_,_,_,a,d,k,f,g⟩ := ih l r (by omega)
      refine ⟨_,_,_,a,d,?_,f,g⟩
      rw [Nat.succ_mul]
      omega

def instructionBound (s : State) := ((request s).stop - (request s).first) * roundBound + 29

theorem begin_bound (s : State) : (beginTrace s).length ≤ 18 := by
  have count (ops : List Arm64.Instr) (t : State) : (decodedEvents ops t).length = ops.length := by
    induction ops generalizing t with
    | nil => rfl
    | cons _ _ ih => simp only [decodedEvents,List.length_cons,ih]
  unfold beginTrace
  split <;> try split
  all_goals simp only [List.length_append,List.length_nil,count] <;> decide +kernel

theorem paired_serial (a : Resources s) (d : Resources b) (same : Public s b) :
    ∃ u v e, LinkedExecution (imageAt s.pc) s e u ∧ LinkedExecution (imageAt b.pc) b e v ∧
      e.length ≤ instructionBound s ∧ Result s u ∧ Result b v := by
  obtain ⟨p,l⟩ := Loop.begin a
  obtain ⟨q,r⟩ := Loop.begin d
  have first : (request b).first = (request s).first := by rw [same.layout]
  rw [first] at r
  have eq := begin_public a.entry d.entry (saved_request s a.good a.valid a.apart)
    (saved_request b d.good d.valid d.apart) same.pc same.stack same.layout
  obtain ⟨_,_,_,h,k,n,f,g⟩ := loop_pair same a d _ l r le_rfl
  rw [←eq] at q
  refine ⟨_,_,_,p.append h,q.append k,?_,f,g⟩
  have := begin_bound s
  rw [List.length_append,instructionBound]
  omega

end Crypto.BlsKeyCacheFill.ARM64
