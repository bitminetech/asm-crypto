import Proofs.BlsG1Add.X86StandardSelectLoop
import Proofs.BlsG1Add.X86StandardRunSite

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Add.Standard.X86_64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append dataAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)

abbrev ReadWord (a : Authority) (address : Val) :=
  ∀ j < 8, canonical (address+BitVec.ofNat 64 j) = true ∧ a.readable (address+BitVec.ofNat 64 j)

abbrev WriteWord (a : Authority) (address : Val) :=
  ∀ j < 8, canonical (address+BitVec.ofNat 64 j) = true ∧ a.writable (address+BitVec.ofNat 64 j)

structure WordGrants (a : Authority) (s : Cpu) : Prop where
  first : ReadWord a (cursorAddress s .rbx 0)
  second : ReadWord a (cursorAddress s .rbp 0)
  general : ReadWord a (cursorAddress s .r13 576)
  doubled : ReadWord a (cursorAddress s .r13 288)
  infinity : ReadWord a (cursorAddress s .r13 0)
  dest : WriteWord a (cursorAddress s .r12 0)

private theorem read_grant (a : Authority) (p : Val) (grants : ReadWord a p) :
    ∀ x ∈ ([⟨false,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact grants _ width

private theorem write_grant (a : Authority) (p : Val) (grants : WriteWord a p) :
    ∀ x ∈ ([⟨true,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact grants _ width

private theorem load_access (s : Cpu) (dst base : GPR) (off : Val) (len : Nat) :
    dataAccesses s (indexedLoad dst base off len) = some [⟨false,cursorAddress s base off,8⟩] := by
  simp [dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,indexedLoad,indexAddress,cursorAddress,Ea.addr,Ea.offset,Scale.toVal,
    BitVec.add_assoc,BitVec.add_comm]

private theorem store_access (s : Cpu) :
    dataAccesses s indexStore = some [⟨true,cursorAddress s .r12 0,8⟩] := by
  simp [dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,indexStore,indexAddress,cursorAddress,Ea.addr,Ea.offset,Scale.toVal,
    BitVec.add_assoc,BitVec.add_comm]

private theorem one_load (a : Authority) (s : Cpu) (dst base : GPR) (off : Val) (len : Nat)
    (granted : ReadWord a (cursorAddress s base off)) : DataGrants a [indexedLoad dst base off len] s :=
  ⟨⟨_,load_access s dst base off len,read_grant _ _ granted⟩,trivial⟩

private theorem flags_no_access (a : Authority) (s : Cpu) (flag dst src : GPR) :
    DataGrants a (testAndMove flag dst src) s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

private theorem overwrite_grants (a : Authority) (s : Cpu) (flag src : GPR)
    (known : ReadWord a (cursorAddress s src 0)) : DataGrants a (overwrite flag src) s := by
  rw [overwrite,data_grants_append]
  exact ⟨one_load _ _ _ _ _ _ known,flags_no_access _ _ _ _ _⟩

private theorem candidates_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (g : WordGrants a s) : DataGrants a firstLoads s := by
  change DataGrants a ([indexedLoad .rax .r13 576 8] ++ [indexedLoad .rcx .r13 288 8] ++
    [indexedLoad .rdx .r13 0 5]) s
  simp only [data_grants_append,Crypto.Poly1305.X86_64.execute_append,execute_single]
  refine ⟨⟨one_load _ _ _ _ _ _ g.general,one_load _ _ _ _ _ _ ?_⟩,one_load _ _ _ _ _ _ ?_⟩
  · rw [index_load _ _ _ _ _ live]
    simpa [cursorAddress,Regs.get_set_ne] using g.doubled
  · simp (disch := assumption) only [index_load]
    simpa [cursorAddress,Regs.get_set_ne] using g.infinity

theorem iteration_grants (a : Authority) (s : Cpu) (live : s.ms = none) (g : WordGrants a s) :
    DataGrants a checkedLoop s := by
  rw [cursor_code,store_sequence_code]
  simp only [data_grants_append,Crypto.Poly1305.X86_64.execute_append,execute_single]
  refine ⟨⟨⟨⟨⟨⟨candidates_data _ _ live g,flags_no_access _ _ _ _ _⟩,flags_no_access _ _ _ _ _⟩,
    overwrite_grants _ _ _ _ ?_⟩,overwrite_grants _ _ _ _ ?_⟩,
    ⟨⟨_,store_access _,write_grant _ _ ?_⟩,trivial⟩⟩,?_
  ⟩
  · simp (disch := first | solve_by_elim | decide) only [load_candidates,tested_move,overwrite_effect]
    simpa [cursorAddress,Regs.get_set_ne] using g.first
  · simp (disch := first | solve_by_elim | decide) only [load_candidates,tested_move,overwrite_effect]
    simpa [cursorAddress,Regs.get_set_ne] using g.second
  · simp (disch := first | solve_by_elim | decide) only [load_candidates,tested_move,overwrite_effect]
    simpa [cursorAddress,Regs.get_set_ne] using g.dest
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem loop_word_grants {a : Authority} {s t : Cpu} {k : Nat} {fi si u v : Bool}
    (rights : SelectionRights s a) (old : LoopFacts s t k fi si u v) (fits : k < 18) : WordGrants a t := by
  have read (candidate : Candidate) : ReadWord a (candidate.address s+BitVec.ofNat 64 (8 * k)) := by
    intro j width
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact rights.reads candidate _ (caller_region_contains_offset _ (rights.sourceValid candidate) _
      (by change _ < 144; omega))
  have w : WriteWord a (s.regs.get .r12+BitVec.ofNat 64 (8 * k)) := by
    intro j width
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact rights.writes _ (caller_region_contains_offset _ rights.outputValid _
      (by change _ < 144; omega))
  have seen (r : GPR) (off : Val) : cursorAddress t r off = t.regs.get r+off+BitVec.ofNat 64 (8 * k) := by
    unfold cursorAddress
    rw [old.cursor,BitVec.add_assoc,BitVec.add_comm _ off,← BitVec.add_assoc]
  have first : t.regs.get .rbx = s.regs.get .rbx := old.bases .first
  have second : t.regs.get .rbp = s.regs.get .rbp := old.bases .second
  have generic : t.regs.get .r13+576#64 = s.regs.get .r13+576#64 := old.bases .general
  have doubled : t.regs.get .r13+288#64 = s.regs.get .r13+288#64 := old.bases .doubled
  have inf : t.regs.get .r13 = s.regs.get .r13 := old.bases .infinity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [seen,first,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]; exact read .first
  · rw [seen,second,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]; exact read .second
  · rw [seen,show (576 : Val) = 576#64 from rfl,generic]; exact read .general
  · rw [seen,show (288 : Val) = 288#64 from rfl,doubled]; exact read .doubled
  · rw [seen,inf,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]; exact read .infinity
  · rw [seen,old.dst,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]; exact w

def loopTrace (s : Cpu) : Nat → List Event
  | 0 => []
  | k+1 => loopTrace s k ++ wrapperEvents checkedLoop (selectLoop s k)

theorem loop_path {base : Val} {s : Cpu} {a : Authority} {fi si u v : Bool}
    (placed : Placed base s) (code : Crypto.X86_64.Linked.CodeAuthority x86SelectInstructions (Image.selector.address base) a)
    (pc : s.rip = Image.selector.address base+551#64)
    (rights : SelectionRights s a) (live : s.ms = none) (cursor : s.regs.get .rdi = 0#64)
    (count : s.regs.get .r14 = 18#64) (flags : FlagsFor s fi si u v)
    (n : Nat) (bound : n ≤ 18) : LinkedReplay (family base) a s (loopTrace s n) (selectLoop s n) := by
  have valid : canonical s.rip = true := by
    rw [pc]
    exact (code.code 551 (by decide +kernel)).1
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    have head := ih (by omega)
    have old := selection_facts s rights valid live cursor count flags k (by omega)
    have now := selection_facts s rights valid live cursor count flags (k+1) bound
    have entry : (selectLoop s k).rip = (Image.selector.address base)+BitVec.ofNat 64 551 := by
      rw [old.pc,if_neg (by omega : k ≠ 18)]; exact pc
    have loaded := head.keeps_code code (placed.images .selector)
    obtain ⟨events,walk,_,rfl⟩ := selector_replay selector_loop_fragment entry loaded code
      (iteration_grants _ _ old.live (loop_word_grants rights old (by omega))) now.live
    exact head.append walk

end Crypto.BlsG1Add.Standard.X86_64
